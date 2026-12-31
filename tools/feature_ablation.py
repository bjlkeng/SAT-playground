#!/usr/bin/env python3
"""Current-solver feature ablation on the profile20 suite.

Process (per the 2026-05-30 design):
  * Target suite = benchmarks/profile20 (10 easy control + 10 hard headroom).
  * Decision metric = aggregate PAR-2 over all 20, with easy-10 / hard-10 reported separately.
  * Parallelism = --jobs workers pinned to physical cores 0..jobs-1 (taskset), one bench -j1 each
    over a jobs-way shard; siblings left idle for clean timing. Default 4 jobs; for faster feature
    iteration on a quiet host use --jobs 5 (cores 0-4). Cap --mem-mb so jobs x mem fits RAM.
  * 3% repeat rule: a config within +/-3% of the baseline PAR-2 is in the noise band -> rerun
    (up to n=3, take the mean); a clear (>3%) win/loss is accepted from n=1.
  * Two stages: Stage 1 screens every config at 300 s on all 20; Stage 2 (separate invocation)
    re-runs a shortlist at a long timeout on the hard-10 only to measure real headroom.

Each config is a same-binary SAT_* env toggle on the current solver (built once); `solver10`
defaults to the solver/10-bve-subsume reference floor. Flag `requires` deps (CONFIG_SCHEMA.csv) are
encoded so no toggle is a silent no-op; parent-only controls (use_lbd, lbd_tiered, fstab) are
included for attribution.

Usage:
  python3 tools/feature_ablation.py --stage1 [--timeout 300] [--mem-mb 14000] [--jobs 4]
  python3 tools/feature_ablation.py --stage2 --configs tag1,tag2 [--timeout 900]
  python3 tools/feature_ablation.py --seedgate --configs <tag> --seeds 5 --jobs 5   # 5 threads x 5 seeds
  # gate on the 100-instance sat-comp-2025-medium suite at the single default seed (nextbeads default):
  python3 tools/feature_ablation.py --seedgate --configs default --suite sat-comp-2025-medium --seeds 1
  # measure a NEW feature flag ad-hoc (no CONFIG_MAP edit) — A/B candidate vs baseline:
  python3 tools/feature_ablation.py --seedgate --env "SAT_NEWFEAT=on" --tag newfeat --seeds 5 --jobs 5
  python3 tools/feature_ablation.py --seedgate --env ""              --tag baseline --seeds 5 --jobs 5
  # A/B (or N-way) with a SIMULTANEOUS, interleaved, fair shared-core run (defaults: 32 cores, 16GB, 30min):
  python3 tools/feature_ablation.py --arm "cand:SAT_NEWFEAT=on" --arm "base:"            # A vs B, one shot
  python3 tools/feature_ablation.py --arm "cand:SAT_X=on" --arm "base:" --arm solver10   # N-way + s10 floor
  # keep chosen solver lines of every run (one <run>/<arm>/kept.tsv each, appended as runs end):
  python3 tools/feature_ablation.py --arm "on:SAT_EXTRA_ARGS=--freewalk=2" --arm "base:" \
      --keep-lines "c freewalk " --keep-lines "c workclock "
  python3 tools/feature_ablation.py --smoke           # 2 configs x 2 instances, fast self-check

Compressed suite CNFs used by --seedgate/--arm are expanded into a TemporaryDirectory and removed
after the run, along with solver proof scratch. Set SAT_ABLATION_TMPDIR=/path/with/space to choose
the temporary filesystem for large suites.

Before launching a parallel sweep, check for competing solver/bench processes (the script prints a
contention warning at startup; the agent must `ps`/`pgrep` and ASK the user first per CLAUDE.md).
"""
from __future__ import annotations
import argparse, contextlib, csv, gzip, lzma, os, re, shlex, shutil, subprocess, sys, tempfile, threading, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import compare_bench  # noqa: E402

SUITE = ROOT / "benchmarks" / "profile20"
SELECTION = SUITE / "selection.csv"


def resolve_suite(name: str | None) -> Path:
    """Resolve a --suite/SAT_ABLATION_SUITE value to a benchmark directory.

    Accepts a bare suite name ('sat-comp-2025-medium'), a repo-relative path
    ('benchmarks/sat-comp-2025-medium'), or an absolute path. Empty/None keeps
    the profile20 default. Suites without a selection.csv (e.g. the 100-instance
    sat-comp-2025-medium set) are enumerated directly by instances().
    """
    if not name:
        return ROOT / "benchmarks" / "profile20"
    p = Path(name)
    if p.is_absolute():
        return p
    for cand in (ROOT / name, ROOT / "benchmarks" / name):
        if cand.exists():
            return cand
    return ROOT / "benchmarks" / name


def _solver_sort_key(path: Path) -> tuple[int, str]:
    prefix = path.name.split("-", 1)[0]
    try:
        return int(prefix), path.name
    except ValueError:
        return -1, path.name


def current_solver(default: str | None = None) -> str:
    candidate = (
        default
        or os.environ.get("SAT_TARGET_SOLVER")
        or os.environ.get("SAT_CURRENT_SOLVER")
        or os.environ.get("SAT_SOLVER")
    )
    if candidate:
        path = Path(candidate)
        if path.is_absolute():
            try:
                return str(path.resolve().relative_to(ROOT))
            except ValueError:
                return str(path)
        return candidate
    solvers = [
        path for path in (ROOT / "solver").glob("[0-9][0-9]-*")
        if (path / "build.sh").is_file() and (path / "run.sh").is_file()
    ]
    if not solvers:
        raise SystemExit("no solver/NN-* directory with build.sh and run.sh found")
    return str(sorted(solvers, key=_solver_sort_key)[-1].relative_to(ROOT))


S11 = current_solver()
S10 = os.environ.get("SAT_REFERENCE_SOLVER", "solver/10-bve-subsume")


def kissat_cli(solver_dir: str) -> bool:
    """True for solvers whose binary takes the kissat command line.

    Solver 13 onward are kissat ports: `sat-solver [options] <cnf> [<proof file>]`. The second
    positional argument is a DRAT proof FILE (a directory there is an error), the seed and every
    other knob are kissat options (`--seed=N`, `--eliminateint=N`, ...), and SAT_* env toggles are
    ignored. Solvers 10-12 take `<cnf> <outdir>` and read SAT_SEED / SAT_STATS_JSON from the env.
    """
    try:
        return int(Path(solver_dir).name.split("-", 1)[0]) >= 13
    except ValueError:
        return False


WORKCLOCK_RE = re.compile(r"^c workclock (.*)$", re.M)


def parse_workclock(stdout_text: str) -> dict[str, str]:
    """The solver's `c workclock ...` exit line as {key: value}; {} when there is none.

    Solver 13 prints it on every exit, including the SIGTERM from `timeout`, so a TIMEOUT cell
    still reports the work it consumed. `work` is the work clock W = ticks + k_res x
    eliminate_resolutions (CLAUDE.md 'Evaluation'); k_res lives in the solver and is echoed back.
    """
    found = WORKCLOCK_RE.findall(stdout_text)
    if not found:
        return {}
    out: dict[str, str] = {}
    for tok in found[-1].split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            out[k] = v
    return out


TSV_HEADER = ("config\tinstance\tseed\tresult\ttime_s\tconflicts\tpropagations\tdecisions\ttimeout"
              "\tverified\tticks\teliminate_resolutions\twork\tnote\n")
NA_WORK = ("NA", "NA", "NA")
# Why a run ended without an answer, from its stderr: a Rust panic (solver 13 aborts on panic, the
# same SIGABRT as an allocation failure, so only this line tells them apart) or an out-of-memory
# abort. Recorded in the TSV's `note` column so rl_sweep_report.py can class the exit.
DEATH_NOTE_RE = re.compile(r"panicked at|memory allocation of .* failed|out of memory|fatal error|"
                           r"error: ", re.I)


def death_note(stderr_text: str) -> str:
    for ln in stderr_text.splitlines():
        if DEATH_NOTE_RE.search(ln):
            return " ".join(ln.split())[:160].replace("\t", " ")
    return ""


def write_results_tsv(tsv: Path, tag: str, rows, timeout: int) -> None:
    """Gate-compatible per-cell TSV. rows: (stem, seed, res, dt, cf, pr, dc, ver, (ticks, elim, work), note).

    The three work-clock columns come from the solver's exit line and are NA (never 0) when a cell
    printed none: a crash, a hard kill, or a binary older than plan step A'. `note` is the stderr
    line that explains a run with no answer (panic v out-of-memory), else empty.
    """
    with open(tsv, "w") as f:
        f.write(TSV_HEADER)
        for stem, seed, res, dt, cf, pr, dc, ver, wc, note in sorted(rows):
            f.write(f"{tag}\t{stem}\t{seed}\t{res}\t{dt:.3f}\t{cf}\t{pr}\t{dc}\t{timeout}\t{ver}"
                    f"\t{wc[0]}\t{wc[1]}\t{wc[2]}\t{note}\n")
# One more try with more memory for a run that died on memory (the owner's decision of
# 2026-11-27: "Yes give mem out cases 30GB if they fail"). Runs keep the limit of --mem-mb, 16 GB by
# the standing rule; a run that ends on a failed allocation under it is run once more, on the same
# core, under --mem-retry-mb (30 GB, the SAT Competition's limit), and at most --mem-retry-jobs such
# runs go at the same time. The cell's row is the second run's; what the first run was goes to
# <run>/<arm>/retries.tsv (and <run>/retries.tsv in a --seedgate run), which tools/as_report.py reads.
MEM_RETRY = {"mb": 0, "slots": None}
RETRIES = {}                    # a job's scratch directory -> what its first run was
RETRIES_LOCK = threading.Lock()
MEMORY_DEATH_RE = re.compile(r"memory allocation of .* failed|out[ -]of[ -]memory", re.I)
RETRIES_HEADER = ("config\tinstance\tseed\tfirst_mem_mb\tfirst_result\tfirst_time_s\tfirst_note"
                  "\tretry_mem_mb\tresult\ttime_s\tverified\n")


def died_on_memory(out: tuple) -> bool:
    """The run of _solve_one_on_core() ended on a failed allocation: no answer, or a status line
    and then the abort (a model cut short), with the allocator's line on the error stream."""
    res, note = out[0], out[7] or ""
    if not MEMORY_DEATH_RE.search(note):
        return False
    return res.startswith("UNKNOWN_rc") or note.startswith("exit rc=")


def note_retry(folder: Path, tag: str, stem: str, seed: int, odir: Path, out: tuple) -> bool:
    """If the job with scratch directory `odir` was run a second time, write its row to
    <folder>/retries.tsv (appended as each run ends, so a long run's rows survive a crash)."""
    with RETRIES_LOCK:
        first = RETRIES.pop(str(odir), None)
        if first is None:
            return False
        tsv = folder / "retries.tsv"
        new = not tsv.exists()
        folder.mkdir(parents=True, exist_ok=True)
        with open(tsv, "a") as fh:
            if new:
                fh.write(RETRIES_HEADER)
            fh.write(f"{tag}\t{stem}\t{seed}\t{first['mem_mb']}\t{first['result']}\t{first['time_s']:.3f}"
                     f"\t{first['note']}\t{first['retry_mb']}\t{out[0]}\t{out[1]:.3f}\t{out[5]}\n")
    return True


CORES = [0, 1, 2, 3]            # default worker cores; overridden by preflight()
TOL = 0.03                      # 3% noise band for the repeat rule


def numa_balanced_cores(jobs: int) -> list:
    """Worker-core order balanced across CPU sockets.

    Alternates sockets over PHYSICAL cpus first (one hyperthread per core),
    then SMT siblings, so any prefix of the list splits evenly across the
    packages. The old `range(jobs)` pin put 18 workers on socket 0 and only
    14 on socket 1 for --jobs 32 on the 2x18-core host, loading one memory
    domain harder than the other. Topology from `lscpu -p=CPU,CORE,SOCKET`;
    falls back to range(jobs) if parsing fails (e.g. single-socket VMs,
    missing lscpu). Mirrored by tools/run_kissat_full.sh — keep in sync.
    """
    try:
        out = subprocess.run(["lscpu", "-p=CPU,CORE,SOCKET"],
                             stdout=subprocess.PIPE, text=True, check=True).stdout
        first, rest = {}, {}
        for line in out.splitlines():
            if line.startswith("#") or not line.strip():
                continue
            cpu, core, sock = (int(x) for x in line.split(",")[:3])
            key = (sock, core)
            if key not in first:
                first[key] = cpu
            else:
                rest.setdefault(key, []).append(cpu)
        sockets = sorted({s for s, _ in first})
        phys = {s: sorted(c for (sk, _), c in first.items() if sk == s) for s in sockets}
        sibs = {s: sorted(c for (sk, _), cs in rest.items() if sk == s for c in cs)
                for s in sockets}
        order = []
        for pool in (phys, sibs):
            idx = {s: 0 for s in sockets}
            remaining = sum(len(v) for v in pool.values())
            while remaining:
                for s in sockets:
                    if idx[s] < len(pool[s]):
                        order.append(pool[s][idx[s]])
                        idx[s] += 1
                        remaining -= 1
        if 0 < jobs <= len(order):
            return order[:jobs]
    except Exception:
        pass
    return list(range(max(1, jobs)))


def core_threads(cpu: int) -> set:
    """The hardware threads of the physical core that `cpu` is one of (itself and its SMT sibling)."""
    try:
        text = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read_text()
        out = set()
        for part in text.strip().split(","):
            lo, _, hi = part.partition("-")
            out.update(range(int(lo), int(hi or lo) + 1))
        return out if cpu in out else {cpu}
    except (OSError, ValueError):
        return {cpu}


def job_cpus(core: int) -> set:
    """Where the processes of the job on `core` may run: the hardware threads of that core.

    A thread that is itself another job's core is left out. That only happens with more jobs than
    physical cores, when numa_balanced_cores() hands the second threads out as cores of their own.
    """
    return {core} | (core_threads(core) - set(CORES))


_PIN_WARNED = threading.Event()


@contextlib.contextmanager
def on_own_core(core: int):
    """Keep the calling worker thread, and so every process it starts, on its job's own core.

    The solver is pinned to `core` by taskset. The answer checkers (tools/verify_sat.py, drat-trim,
    VeriPB) are started from the worker thread after the solver has ended, and until 2026-11-18
    nothing pinned them: the kernel put some on the second hardware thread of a core where another
    job's solver was running, and that solver ran at about 60% of its speed meanwhile (the same build
    twice differed by -38% to +75% in clock ticks on a cell; bead SAT-playground-209). A child
    inherits the affinity of the thread that starts it, and on Linux os.sched_setaffinity(0, ...) sets
    it for the calling thread alone. So the checkers run on the job's core, which is free once the
    solver has ended (the job gives its core back only after the check). The thread's own mask is put
    back afterwards. Where the mask cannot be set (not Linux, or a cpuset that leaves the core out)
    the job runs unconfined, as before, and one warning is printed.
    """
    before = None
    try:
        before = os.sched_getaffinity(0)
        os.sched_setaffinity(0, job_cpus(core))
    except (AttributeError, OSError) as e:
        before = None
        if not _PIN_WARNED.is_set():
            _PIN_WARNED.set()
            print(f"[preflight] WARNING: cannot keep a job's checkers on its core ({e}); "
                  "they run unpinned and can slow other jobs' solvers", flush=True)
    try:
        yield
    finally:
        if before is not None:
            try:
                os.sched_setaffinity(0, before)
            except OSError:
                pass


def preflight(args) -> None:
    """Pin workers to a socket-balanced core list and warn about contention / memory.

    --jobs sets BOTH the worker count and the cores used: taskset over
    `numa_balanced_cores(jobs)` — physical cpus split evenly across the sockets
    (16+16 for --jobs 32 on the 2x18 host), SMT siblings only past the physical
    count. We do NOT prompt here
    (sweeps usually run backgrounded); we print loud warnings. The agent-facing rule (CLAUDE.md)
    is to check `ps`/`pgrep` and ASK the user before launching when other solver jobs are running.
    """
    global CORES
    CORES = numa_balanced_cores(max(1, args.jobs))
    # A run beside another run that holds the default cores (2026-12-19, bead SAT-playground-dhs.1):
    # SAT_ABLATION_CORES=28,29,30,31 names the worker cores, one a job, in that order.
    fixed = os.environ.get("SAT_ABLATION_CORES", "").strip()
    if fixed:
        try:
            CORES = [int(c) for c in fixed.split(",")]
        except ValueError:
            sys.exit("SAT_ABLATION_CORES: a comma-separated list of cpu numbers")
        if len(CORES) != max(1, args.jobs) or len(set(CORES)) != len(CORES) or not set(CORES) <= os.sched_getaffinity(0):
            sys.exit(f"SAT_ABLATION_CORES must name --jobs ({args.jobs}) different cpus this process may use")
    # memory sanity: jobs x per-job cap must fit physical RAM or the OOM-killer reaps workers
    try:
        total_mb = next(int(l.split()[1]) for l in open("/proc/meminfo")
                        if l.startswith("MemTotal")) // 1024
        want_mb = args.jobs * args.mem_mb
        # the second tries of runs that died on memory hold their job's slot, with the larger limit
        retry_mb, retry_jobs = getattr(args, "mem_retry_mb", 0) or 0, getattr(args, "mem_retry_jobs", 0) or 0
        if retry_mb > args.mem_mb:
            want_mb += min(retry_jobs, args.jobs) * (retry_mb - args.mem_mb)
        if want_mb > total_mb * 9 // 10:
            safe = total_mb * 9 // 10 // max(1, args.jobs)
            print(f"[preflight] WARNING: {args.jobs} jobs x {args.mem_mb}MB = {want_mb}MB > 90% of "
                  f"{total_mb}MB RAM; lower --mem-mb to ~{safe} to avoid OOM-kill.", flush=True)
    except Exception:
        pass
    # contention: any other solver/bench process on the same cores taints PAR-2 timing
    try:
        me = str(os.getpid())
        out = subprocess.run(
            ["pgrep", "-af", r"sat-solver|kissat|minisat|tools/bench\.sh|feature_ablation|hard_search"],
            stdout=subprocess.PIPE, text=True).stdout
        others = [l for l in out.splitlines() if l and l.split(" ", 1)[0] != me]
        if others:
            print(f"[preflight] WARNING: {len(others)} existing solver/bench process(es) detected — "
                  "concurrent runs on the same cores contaminate PAR-2 timing. Stop them or confirm "
                  "before trusting results:", flush=True)
            for l in others[:8]:
                print(f"[preflight]   {l}", flush=True)
    except Exception:
        pass
    print(f"[preflight] suite={SUITE.name} cores={CORES} jobs={args.jobs} seeds={args.seeds} "
          f"mem={args.mem_mb}MB/job timeout={args.timeout}s", flush=True)
    if (getattr(args, "mem_retry_mb", 0) or 0) > args.mem_mb:
        print(f"[preflight] a run that dies on memory gets one more try under {args.mem_retry_mb}MB, "
              f"at most {args.mem_retry_jobs} such runs at a time (--mem-retry-mb 0 turns it off)", flush=True)
    if getattr(args, "verify", False):
        drat = "yes" if DRAT_TRIM else "MISSING (UNSAT->no-checker; run tools/setup_checkers.sh)"
        sat_ok = "yes" if VERIFY_SAT.is_file() else "MISSING"
        # built here once, not by the first of many jobs that need it
        try:
            twin = "yes" if twin_gate.tool() else "MISSING"
        except Exception as e:
            twin = (f"NOT BUILT ({e.__class__.__name__}; tools/twin-check): a refutation after a block "
                    "rewriting is checked by proof_gate.py alone and may end as checker-timeout")
        print(f"[preflight] verify=on  sat_checker={sat_ok}  drat_trim={drat}  twin_check={twin}", flush=True)
    else:
        print("[preflight] verify=off (--no-verify): answers trusted, proofs deleted unchecked", flush=True)

# tag -> (solver_dir, {env}).  Empty env = that solver's default profile.
CONFIGS: list[tuple[str, str, dict]] = [
    # --- references ---
    ("baseline",            S11, {}),
    ("solver10",            S10, {}),
    # --- independent singles (no requires) ---
    ("lucky",               S11, {"SAT_LUCKY": "on"}),
    ("chrono",              S11, {"SAT_CHRONO": "on"}),
    ("binary_fast",         S11, {"SAT_BINARY_FAST": "on"}),
    ("restart_reuse_trail", S11, {"SAT_RESTART_REUSE_TRAIL": "on"}),
    ("reorder",             S11, {"SAT_REORDER": "on"}),
    ("otfs",                S11, {"SAT_OTFS": "on"}),                       # clause_min on by default
    ("otss",                S11, {"SAT_OTSS": "on"}),
    # --- LBD family (parent SAT_USE_LBD=on) ---
    ("use_lbd",             S11, {"SAT_USE_LBD": "on"}),                    # parent control
    ("lbd_update_reasons",  S11, {"SAT_USE_LBD": "on", "SAT_LBD_UPDATE_REASONS": "on"}),
    ("lbd_update_pair",     S11, {"SAT_USE_LBD": "on", "SAT_LBD_UPDATE_REASONS": "on",
                                  "SAT_LBD_UPDATE_PROP_REASONS": "on"}),
    ("lbd_tiered",          S11, {"SAT_USE_LBD": "on", "SAT_REDUCE": "lbd-tiered"}),   # parent control
    ("reduce_tier2",        S11, {"SAT_USE_LBD": "on", "SAT_REDUCE": "lbd-tiered",
                                  "SAT_REDUCE_TIER2_AT_BUDGET": "on"}),
    ("watch_compact",       S11, {"SAT_USE_LBD": "on", "SAT_REDUCE": "lbd-tiered",
                                  "SAT_WATCH_COMPACT": "on"}),
    # --- focused-stable family (parent stack) ---
    ("fstab",               S11, {"SAT_USE_LBD": "on", "SAT_SEARCH_MODE": "focused-stable",
                                  "SAT_MODE_USE_TICKS": "on"}),
    ("fstab_novmtf",        S11, {"SAT_USE_LBD": "on", "SAT_SEARCH_MODE": "focused-stable",
                                  "SAT_MODE_USE_TICKS": "on", "SAT_VMTF": "off"}),
    ("fstab_lbdtier",       S11, {"SAT_USE_LBD": "on", "SAT_SEARCH_MODE": "focused-stable",
                                  "SAT_MODE_USE_TICKS": "on", "SAT_REDUCE": "lbd-tiered"}),
    ("fstab_rephase",       S11, {"SAT_USE_LBD": "on", "SAT_SEARCH_MODE": "focused-stable",
                                  "SAT_MODE_USE_TICKS": "on", "SAT_REPHASE": "on"}),
    ("fstab_full",          S11, {"SAT_USE_LBD": "on", "SAT_SEARCH_MODE": "focused-stable",
                                  "SAT_MODE_USE_TICKS": "on", "SAT_REDUCE": "lbd-tiered",
                                  "SAT_REPHASE": "on"}),
    # --- clause minimization + shrink (inblock = kissat-style in-block minimize+shrink;
    #     SH-A/SH-B fix landed 5a01032; bug prz still open so treat as diagnostic) ---
    ("inblock",             S11, {"SAT_CLAUSE_MIN": "inblock"}),
    ("inblock_otfs_otss",   S11, {"SAT_CLAUSE_MIN": "inblock", "SAT_OTFS": "on", "SAT_OTSS": "on"}),
    # --- cross combos ---
    ("lucky_chrono",        S11, {"SAT_LUCKY": "on", "SAT_CHRONO": "on"}),
    ("otfs_otss",           S11, {"SAT_OTFS": "on", "SAT_OTSS": "on"}),
    ("restart_reuse_chrono",S11, {"SAT_RESTART_REUSE_TRAIL": "on", "SAT_CHRONO": "on"}),
]
# --- Sweep 2 (2026-05-31): combine the NEW fstab_lbdtier default with other features. ---
# Empty env == the new default (focused-stable + LBD + ticks + lbd-tiered + vmtf-focused + lucky),
# since that was promoted to the default profile. Each config layers overrides ON TOP of it.
# Two families per the sweep design: (A) focused-stable features newly UNLOCKED by the default
# (the kissat restart/phase stack was invalid/no-op on the old single-mode base), and (B) prior
# singles RE-TESTED on the new base where interactions may flip. Plus hand-picked combos.
# NOTE: validity is non-obvious (requires/conflicts_with); run `--validate --sweep2` before launching.
CONFIGS_V2: list[tuple[str, str, dict]] = [
    # --- references ---
    ("default",             S11, {}),                                  # the new fstab_lbdtier default
    ("solver10",            S10, {}),
    # --- (A) newly-unlocked focused-stable / kissat-native features ---
    ("ema",                 S11, {"SAT_RESTART": "kissat-ema"}),
    ("reluctant",           S11, {"SAT_RESTART": "reluctant"}),
    ("target_phase",        S11, {"SAT_PHASE": "target-then-saved"}),
    ("best_phase",          S11, {"SAT_PHASE": "best-then-target-then-saved"}),
    ("rephase",             S11, {"SAT_REPHASE": "on"}),
    ("reuse_focused",       S11, {"SAT_RESTART_REUSE_TRAIL_FOCUSED": "on"}),
    ("reuse_stable",        S11, {"SAT_RESTART_REUSE_TRAIL_STABLE": "on"}),
    # --- (B) prior singles re-tested on the new base ---
    ("chrono",              S11, {"SAT_CHRONO": "on"}),
    ("binary_fast",         S11, {"SAT_BINARY_FAST": "on"}),
    ("otfs",                S11, {"SAT_OTFS": "on"}),
    ("otss",                S11, {"SAT_OTSS": "on"}),
    ("reorder",             S11, {"SAT_REORDER": "on"}),
    ("reuse_trail",         S11, {"SAT_RESTART_REUSE_TRAIL": "on"}),
    ("lbd_update_reasons",  S11, {"SAT_LBD_UPDATE_REASONS": "on"}),
    ("lbd_update_pair",     S11, {"SAT_LBD_UPDATE_REASONS": "on", "SAT_LBD_UPDATE_PROP_REASONS": "on"}),
    ("reduce_tier2",        S11, {"SAT_REDUCE_TIER2_AT_BUDGET": "on"}),
    ("watch_compact",       S11, {"SAT_WATCH_COMPACT": "on"}),
    # --- hand-picked combos (mechanism-motivated) ---
    ("ema_target",          S11, {"SAT_RESTART": "kissat-ema", "SAT_PHASE": "target-then-saved"}),
    ("ema_target_rephase",  S11, {"SAT_RESTART": "kissat-ema", "SAT_PHASE": "target-then-saved",
                                  "SAT_REPHASE": "on"}),
    ("ema_reuse",           S11, {"SAT_RESTART": "kissat-ema",
                                  "SAT_RESTART_REUSE_TRAIL_FOCUSED": "on",
                                  "SAT_RESTART_REUSE_TRAIL_STABLE": "on"}),
    ("target_rephase",      S11, {"SAT_PHASE": "target-then-saved", "SAT_REPHASE": "on"}),
    ("chrono_ema",          S11, {"SAT_CHRONO": "on", "SAT_RESTART": "kissat-ema"}),
    ("binfast_tier2",       S11, {"SAT_BINARY_FAST": "on", "SAT_REDUCE_TIER2_AT_BUDGET": "on"}),
    ("otfs_otss",           S11, {"SAT_OTFS": "on", "SAT_OTSS": "on"}),
]
# Merged tag->(solver,env) lookup used by run_one_config (tags unique across matrices; the only
# overlap is `solver10`, identical in both, and `default`/`baseline` which are empty-env refs).
CONFIG_MAP = {t: (s, e) for (t, s, e) in CONFIGS + CONFIGS_V2}


def load_halves() -> dict[str, str]:
    halves = {}
    with open(SELECTION) as f:
        for row in csv.DictReader(f):
            halves[row["instance"].strip()] = row["half"]
    return halves


def instances(half: str | None = None) -> list[str]:
    """Suite instance stems (== bench results.csv instance keys).

    profile20 carries a selection.csv with an easy/hard `half` column. Suites
    without one (e.g. sat-comp-2025-medium) are enumerated straight from their
    .cnf.xz files; `--half` is only meaningful for a suite that has halves.
    """
    if SELECTION.exists():
        halves = load_halves()
        out = [name for name, h in halves.items() if half is None or h == half]
        return sorted(out)
    if half:
        raise SystemExit(f"suite {SUITE.name} has no selection.csv, so --half {half!r} "
                         "is unavailable (halves are a profile20-only concept)")
    stems = [p.name[:-len(".cnf.xz")] for p in SUITE.glob("*.cnf.xz")]
    if not stems:
        raise SystemExit(f"no *.cnf.xz instances found in suite {SUITE}")
    return sorted(stems)


def file_for(stem: str) -> str:
    return stem + ".cnf.xz"


def temp_parent() -> str | None:
    """Optional parent for large ablation scratch; defaults to the system temp dir."""
    parent = os.environ.get("SAT_ABLATION_TMPDIR")
    if not parent:
        return None
    Path(parent).mkdir(parents=True, exist_ok=True)
    return parent


def materialize_cnf_instances(insts: list[str], scratch: Path) -> dict[str, Path]:
    """Return plain-CNF paths for solver runs, with generated copies confined to `scratch`.

    The solver binary opens a normal file and does not understand .xz/.gz, so the fair timing path
    still needs a plain CNF outside the measured solver invocation. Keep those expanded files in a
    TemporaryDirectory instead of the campaign log so full medium A/B runs do not leave hundreds of
    GB of decompressed instances behind.
    """
    scratch.mkdir(parents=True, exist_ok=True)
    cnf_for: dict[str, Path] = {}
    for stem in insts:
        plain = SUITE / (stem + ".cnf")
        if plain.is_file():
            cnf_for[stem] = plain
            continue
        gz = SUITE / (stem + ".cnf.gz")
        xz = SUITE / (stem + ".cnf.xz")
        dst = scratch / (stem + ".cnf")
        if gz.is_file():
            with gzip.open(gz, "rb") as src, open(dst, "wb") as out:
                shutil.copyfileobj(src, out)
        elif xz.is_file():
            with lzma.open(xz, "rb") as src, open(dst, "wb") as out:
                shutil.copyfileobj(src, out)
        else:
            raise SystemExit(f"missing CNF for {stem}: expected .cnf, .cnf.gz, or .cnf.xz in {SUITE}")
        cnf_for[stem] = dst
    return cnf_for


def shard(items: list[str], k: int) -> list[list[str]]:
    groups: list[list[str]] = [[] for _ in range(k)]
    for i, it in enumerate(items):        # round-robin so each shard mixes easy+hard
        groups[i % k].append(it)
    return [g for g in groups if g]


def run_one_config(tag: str, out_dir: Path, insts: list[str], timeout: int,
                   mem_mb: int, jobs: int) -> Path:
    """Run one config over `insts` using `jobs` taskset-pinned bench -j1 shards; merge results.csv."""
    solver_dir, env_extra = CONFIG_MAP[tag]
    out_dir.mkdir(parents=True, exist_ok=True)
    merged = out_dir / "results.csv"
    if merged.exists():
        return merged   # resume: already done

    groups = shard(insts, min(jobs, len(insts)))
    procs = []
    shard_csvs = []
    for idx, group in enumerate(groups):
        core = CORES[idx % len(CORES)]
        sd = out_dir / f"shard{idx}"
        bdir = sd / "bench"
        bdir.mkdir(parents=True, exist_ok=True)
        # symlink the shard's instances into a private benchdir
        for stem in group:
            link = bdir / file_for(stem)
            tgt = (SUITE / file_for(stem)).resolve()
            if not link.exists():
                link.symlink_to(tgt)
        ldir = sd / "log"
        env = {**os.environ, **env_extra}
        cmd = ["taskset", "-c", str(core), "bash", "tools/bench.sh",
               "-t", str(timeout), "-m", str(mem_mb), "-j", "1",
               "-d", str(bdir), "--log-dir", str(ldir), solver_dir]
        log_fh = open(sd / "console.log", "w")
        procs.append((idx, subprocess.Popen(cmd, cwd=ROOT, env=env,
                                             stdout=log_fh, stderr=subprocess.STDOUT), log_fh))
        shard_csvs.append(ldir / "results.csv")

    for idx, p, fh in procs:
        p.wait()
        fh.close()

    # merge shard results.csv -> one
    header = None
    rows = []
    for csvp in shard_csvs:
        if not csvp.exists():
            continue
        with open(csvp) as f:
            r = csv.reader(f)
            h = next(r, None)
            if h and header is None:
                header = h
            for row in r:
                rows.append(row)
    if header is None:
        header = ["instance", "result", "verified", "time_s", "timeout", "exit_code"]
    with open(merged, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(sorted(rows))
    return merged


def par2_split(results_csv: Path, timeout: int) -> dict[str, float]:
    rows = compare_bench.read_rows(results_csv)
    halves = load_halves()
    easy = {k: v for k, v in rows.items() if halves.get(k) == "easy"}
    hard = {k: v for k, v in rows.items() if halves.get(k) == "hard"}
    return {
        "all": compare_bench.par2(rows, timeout),
        "easy": compare_bench.par2(easy, timeout),
        "hard": compare_bench.par2(hard, timeout),
        "solved": compare_bench.solved_count(rows),
        "n": len(rows),
    }


def build(solver_dir: str) -> None:
    print(f"[build] {solver_dir}", flush=True)
    subprocess.run(["bash", "build.sh"], cwd=ROOT / solver_dir, check=True)


def append_summary(summary: Path, tag: str, run_idx: int, m: dict, env: dict) -> None:
    new = not summary.exists()
    with open(summary, "a", newline="") as f:
        w = csv.writer(f, delimiter="\t")
        if new:
            w.writerow(["tag", "run", "par2_all", "par2_easy", "par2_hard", "solved", "n", "env"])
        w.writerow([tag, run_idx, f"{m['all']:.3f}", f"{m['easy']:.3f}", f"{m['hard']:.3f}",
                    m["solved"], m["n"], " ".join(f"{k}={v}" for k, v in sorted(env.items()))])


def active_matrix(args):
    """Return (matrix_list, reference_tag) for the requested sweep."""
    if getattr(args, "sweep2", False):
        return CONFIGS_V2, "default"
    return CONFIGS, "baseline"


def stage1(args) -> int:
    matrix, ref_tag = active_matrix(args)
    matrix_map = {t: (s, e) for (t, s, e) in matrix}
    ts = time.strftime("%Y-%m-%d-%H-%M-%S")
    camp = ROOT / "log" / f"feature-ablation-{ts}"
    camp.mkdir(parents=True, exist_ok=True)
    summary = camp / "summary.tsv"
    insts = instances()
    # optional subset: --configs tag1,tag2 runs only those (the reference tag is always kept)
    selected = {t.strip() for t in args.configs.split(",") if t.strip()} if args.configs else None
    run_list = [c for c in matrix if selected is None or c[0] in selected or c[0] == ref_tag]
    print(f"[stage1] {len(run_list)} configs x {len(insts)} instances, t={args.timeout}s "
          f"m={args.mem_mb}MB jobs={args.jobs} ref={ref_tag} -> {camp}", flush=True)

    build(S11)
    build(S10)

    # reference config twice for a stable 3% band
    means: dict[str, dict] = {}
    runs: dict[str, list[dict]] = {}
    for tag, _, env in run_list:
        reps = 2 if tag == ref_tag else 1
        for r in range(1, reps + 1):
            odir = camp / tag / f"r{r}"
            t0 = time.time()
            res = run_one_config(tag, odir, insts, args.timeout, args.mem_mb, args.jobs)
            m = par2_split(res, args.timeout)
            runs.setdefault(tag, []).append(m)
            append_summary(summary, tag, r, m, env)
            print(f"[{tag} r{r}] PAR2 all={m['all']:.1f} easy={m['easy']:.1f} "
                  f"hard={m['hard']:.1f} solved={m['solved']} ({time.time()-t0:.0f}s)", flush=True)
        means[tag] = {k: sum(d[k] for d in runs[tag]) / len(runs[tag])
                      for k in ("all", "easy", "hard")}

    base = means[ref_tag]["all"]
    band = base * TOL

    # 3% repeat rule: configs within +/-band of the reference get one confirming rerun (n=2)
    for tag, _, env in run_list:
        if tag in (ref_tag, "solver10"):
            continue
        while len(runs[tag]) < 2 and abs(means[tag]["all"] - base) <= band:
            r = len(runs[tag]) + 1
            odir = camp / tag / f"r{r}"
            res = run_one_config(tag, odir, insts, args.timeout, args.mem_mb, args.jobs)
            m = par2_split(res, args.timeout)
            runs[tag].append(m)
            append_summary(summary, tag, r, m, env)
            means[tag] = {k: sum(d[k] for d in runs[tag]) / len(runs[tag])
                          for k in ("all", "easy", "hard")}
            print(f"[{tag} repeat r{r}] within 3% -> mean all={means[tag]['all']:.1f}", flush=True)

    # report
    report = camp / "STAGE1.md"
    rows = sorted(((t, means[t]) for t, _, _ in run_list), key=lambda x: x[1]["all"])
    floor = f"solver-10 floor all-20 = {means['solver10']['all']:.1f}." if "solver10" in means \
            else "(solver-10 floor not in this subset run)"
    lines = [f"# Stage-1 feature ablation on profile20 ({ts})", "",
             f"Reference config `{ref_tag}` all-20 PAR-2 = **{base:.1f}**; 3% band = +/-{band:.1f}. "
             f"{floor}", "",
             "| config | all-20 Δ | all-20 | easy-10 | hard-10 | n |", "|---|---:|---:|---:|---:|---:|"]
    for t, m in rows:
        d = m["all"] - base
        verdict = "WIN" if d < -band else ("regress" if d > band else "neutral")
        if t == ref_tag: verdict = "—"
        lines.append(f"| {t} | {d:+.1f} {verdict} | {m['all']:.1f} | {m['easy']:.1f} | "
                     f"{m['hard']:.1f} | {len(runs[t])} |")
    # Stage-2 shortlist: net all-20 win, or any hard-10 improvement vs the reference beyond band
    ref_hard = means[ref_tag]["hard"]
    shortlist = [t for t, _, _ in run_list if t not in (ref_tag, "solver10")
                 and (means[t]["all"] < base - band
                      or means[t]["hard"] < ref_hard - ref_hard * TOL)]
    lines += ["", "## Proposed Stage-2 shortlist (long-timeout, hard-10)",
              ", ".join(shortlist) if shortlist else "(none beat the reference beyond 3% — review manually)"]
    report.write_text("\n".join(lines) + "\n")
    (camp / "DONE").write_text("stage1 complete\n")
    print("\n".join(lines), flush=True)
    print(f"\n[stage1] DONE -> {report}", flush=True)
    return 0


def stage2(args) -> int:
    tags = [t.strip() for t in args.configs.split(",") if t.strip()]
    ts = time.strftime("%Y-%m-%d-%H-%M-%S")
    camp = ROOT / "log" / f"feature-ablation-stage2-{ts}"
    camp.mkdir(parents=True, exist_ok=True)
    summary = camp / "summary.tsv"
    insts = instances("hard")
    print(f"[stage2] {tags} on {len(insts)} hard instances t={args.timeout}s", flush=True)
    build(S11); build(S10)
    for tag in ["baseline", "solver10"] + [t for t in tags if t not in ("baseline", "solver10")]:
        _, env = CONFIG_MAP[tag]
        odir = camp / tag / "r1"
        res = run_one_config(tag, odir, insts, args.timeout, args.mem_mb, args.jobs)
        m = par2_split(res, args.timeout)
        append_summary(summary, tag, 1, m, env)
        print(f"[{tag}] hard PAR2={m['hard']:.1f} solved={m['solved']}/{m['n']}", flush=True)
    (camp / "DONE").write_text("stage2 complete\n")
    print(f"[stage2] DONE -> {camp}", flush=True)
    return 0


def smoke(args) -> int:
    """Fast self-check: baseline + chrono on 2 instances, short timeout."""
    camp = ROOT / "log" / "feature-ablation-smoke"
    if camp.exists():
        shutil.rmtree(camp)
    camp.mkdir(parents=True)
    insts = instances("easy")[:2]
    print(f"[smoke] instances={insts}", flush=True)
    build(S11)
    for tag in ("baseline", "chrono"):
        _, env = CONFIG_MAP[tag]
        res = run_one_config(tag, camp / tag, insts, 60, args.mem_mb, 2)
        m = par2_split(res, 60)
        print(f"[smoke {tag}] env={env} -> {compare_bench.read_rows(res)}", flush=True)
        print(f"[smoke {tag}] PAR2 all={m['all']:.1f} solved={m['solved']}/{m['n']}", flush=True)
    print("[smoke] ok", flush=True)
    return 0


def parse_env_arg(spec: str) -> dict:
    """Parse --env 'SAT_X=on,SAT_Y=2' -> {'SAT_X':'on','SAT_Y':'2'}.  '' -> {} (the solver default)."""
    env = {}
    for kv in spec.split(","):
        kv = kv.strip()
        if not kv:
            continue
        if "=" not in kv:
            raise SystemExit(f"--env entry {kv!r} must be KEY=VALUE")
        k, v = kv.split("=", 1)
        env[k.strip()] = v.strip()
    return env


def env_slug(env: dict) -> str:
    """Short filesystem-safe label for an ad-hoc env dict (names the seedgate-<tag> dir + gate TSV)."""
    if not env:
        return "adhoc-default"
    parts = [f"{k.replace('SAT_', '').lower()}{str(v).lower().replace('.', '').replace('-', '')}"
             for k, v in sorted(env.items())]
    return ("adhoc-" + "-".join(parts))[:60]


def seedgate(args) -> int:
    """Multi-seed per-(config,instance,seed) sweep -> gate-compatible TSV (2026-06-02 procedure).

    The standard pre-keep/pre-promote measurement: run a config across N seeds (default 10) on each
    instance, capturing conflicts (deterministic per (config,seed), contention-immune) for the
    lexicographic solved->conflicts->PAR-2 decision. Decompresses compressed CNFs into a temporary
    scratch directory that is deleted after the run (the solver does not read .xz directly), runs N
    workers pinned to physical cores, and writes one TSV per config that check_promotion_gate.py
    --multiseed consumes.

    Usage: --seedgate --tag <config-tag> [--seeds 10] [--timeout 600] on the suite's instances.
    """
    import shutil
    if getattr(args, "env", None) is not None:
        # ad-hoc mode: measure ANY config/feature flag without registering it in CONFIG_MAP
        env_extra = parse_env_arg(args.env)
        solver_dir = (getattr(args, "solver", None) or S11)
        tag = (getattr(args, "tag", "") or "").strip() or args.configs.strip() or env_slug(env_extra)
    else:
        tag = args.configs.strip() or "default"
        if tag not in CONFIG_MAP:
            print(f"unknown config tag {tag!r}; known: {sorted(CONFIG_MAP)}", flush=True)
            return 2
        solver_dir, env_extra = CONFIG_MAP[tag]
    seeds = list(range(args.seeds))
    insts = instances(args.half if getattr(args, "half", None) else None)
    ts = time.strftime("%Y-%m-%d-%H-%M-%S")
    camp = ROOT / "log" / f"seedgate-{tag}-{ts}"
    camp.mkdir(parents=True, exist_ok=True)
    build(solver_dir)

    tmp_ctx = tempfile.TemporaryDirectory(prefix=f"seedgate-{tag}-", dir=temp_parent())
    tmp_root = Path(tmp_ctx.name)
    scratch = tmp_root / "cnf"
    work_root = tmp_root / "work"
    cnf_for = materialize_cnf_instances(insts, scratch)

    jobs = [(i, stem, seed) for i, (stem, seed) in enumerate(
        (s, sd) for s in insts for sd in seeds)]
    print(f"[seedgate] tag={tag} {len(jobs)} runs ({len(insts)} inst x {len(seeds)} seeds) "
          f"t={args.timeout}s m={args.mem_mb}MB jobs={len(CORES)} tmp={tmp_root} -> {camp}", flush=True)

    # Free-core pool: one physical core per running job (get() on start, put() on finish), identical
    # to abtest(). This GUARANTEES each concurrent run owns a distinct physical core even under uneven
    # instance runtimes. A static `CORES[idx % len(CORES)]` pin (the pre-2026-07-03 seedgate default)
    # double-books a core the moment a later job (idx >= len(CORES)) starts while its index-congruent
    # earlier job is still running — inflating that cell's PAR-2 with hyperthread/scheduler contention
    # while another core sits idle. The pool checks a core back in only when a run actually finishes,
    # so there is never more than one running job per core. Solve/scrape/proof-cleanup are shared with
    # abtest via _solve_one so the two modes cannot drift.
    import queue
    from concurrent.futures import ThreadPoolExecutor
    core_pool = queue.Queue()
    for c in CORES:
        core_pool.put(c)

    try:
        def run(job):
            idx, stem, seed = job
            core = core_pool.get()
            try:
                res, dt, cf, pr, dc, ver, wc, note = _solve_one(
                    core, solver_dir, env_extra, cnf_for[stem], work_root / f"{idx}",
                    args.timeout, args.mem_mb, seed, verify=args.verify)
            finally:
                core_pool.put(core)
            note_retry(camp, tag, stem, seed, work_root / f"{idx}", (res, dt, cf, pr, dc, ver, wc, note))
            return (stem, seed, res, dt, cf, pr, dc, ver, wc, note)

        results = []
        with ThreadPoolExecutor(max_workers=len(CORES)) as ex:
            for r in ex.map(run, jobs):
                results.append(r)
                vtag = "" if r[7] in ("ok", "off", "skip") else f" verify={r[7]}"
                print(f"  {r[0][:26]}/s{r[1]} {r[2]} {r[3]:.0f}s conf={r[4]}{vtag}", flush=True)
                if r[7] == "FAIL":
                    print(f"    *** CORRECTNESS ALERT: {r[0]}/s{r[1]} reported {r[2]} but verification FAILED "
                          f"(invalid SAT model or bad DRAT proof) — a real bug; do not trust this run.", flush=True)
    finally:
        tmp_ctx.cleanup()

    tsv = camp / "results.tsv"
    write_results_tsv(tsv, tag, results, args.timeout)
    (camp / "DONE").write_text("seedgate complete\n")
    solved = sum(1 for r in results if r[2].upper() in ("SAT", "UNSAT", "SATISFIABLE", "UNSATISFIABLE"))
    fails = [r for r in results if r[7] == "FAIL"]
    print(f"[seedgate] DONE solved={solved}/{len(results)} verify_fail={len(fails)} -> {tsv}", flush=True)
    if fails:
        print("[seedgate] *** VERIFICATION FAILURES: "
              + ", ".join(f"{r[0]}/s{r[1]}({r[2]})" for r in fails[:8]), flush=True)
    return 0


def parse_arm(spec: str, default_solver: str) -> tuple[str, str, dict]:
    """'tag:ENVSPEC' -> (tag, solver_dir, env); no ':' -> a registered CONFIG_MAP tag.

    'cand:SAT_X=on,SAT_Y=2' -> ('cand', default_solver, {SAT_X:on, SAT_Y:2})
    'base:'                  -> ('base', default_solver, {})            # ':' + empty env = solver default
    'solver10'               -> CONFIG_MAP lookup (its own solver_dir + env; lets you A/B vs the floor)
    """
    if ":" in spec:
        tag, envspec = spec.split(":", 1)
        tag = tag.strip()
        if not tag:
            raise SystemExit(f"--arm {spec!r}: empty tag before ':'")
        return tag, default_solver, parse_env_arg(envspec)
    tag = spec.strip()
    if tag not in CONFIG_MAP:
        raise SystemExit(f"--arm {spec!r}: not a CONFIG_MAP tag and has no ':ENV'. Use 'tag:SAT_X=on' "
                         f"(':' with empty env = baseline), or a registered tag from CONFIG_MAP.")
    solver_dir, env = CONFIG_MAP[tag]
    return tag, solver_dir, env


def pick_baseline(tags: list[str], explicit: str) -> str:
    """Choose the A/B reference arm: --baseline if given, else a conventionally-named arm, else last."""
    if explicit:
        if explicit not in tags:
            raise SystemExit(f"--baseline {explicit!r} is not one of the arms: {tags}")
        return explicit
    for pref in ("baseline", "base", "default", "prev", "previous"):
        for t in tags:
            if t.lower() == pref:
                return t
    return tags[-1]


VERIFY_SAT = ROOT / "tools" / "verify_sat.py"
sys.path.insert(0, str(ROOT / "tools"))
import proof_gate  # noqa: E402  (the UNSAT checker, shared with validate_solver_result.py)
import twin_gate  # noqa: E402  (the same checks for a refutation after a block rewriting)


def _find_drat_trim() -> str | None:
    local = ROOT / "tools" / "checkers" / "drat-trim" / "drat-trim"
    if local.is_file() and os.access(local, os.X_OK):
        return str(local)
    return shutil.which("drat-trim")


DRAT_TRIM = _find_drat_trim()
# solver 13's line for a run in which the twin-block step (option factortwin) wrote a block with a
# new variable: status=rewritten, or, when a later round was cut, limit, no-room or stopped
REWRITTEN = re.compile(r"^c factortwin status=\S.* blocks=[1-9]", re.M)


def _check_refutation(cnf_path: Path, proof: Path, stdout_text: str, timeout: float) -> str:
    """The proof check of an UNSATISFIABLE answer: tools/proof_gate.py's verdict.

    One kind of run goes through tools/twin_gate.py instead: a run whose own output says that the
    twin-block step rewrote its formula (REWRITTEN). Its proof defines a new variable for every
    block, and drat-trim walks every clause it holds for each of those definitions, hours on a
    formula of 13 million clauses. twin_gate checks the definitions itself, moves them into the
    formula and hands the rest to drat-trim; its verdicts are the gate's. Every other run is
    checked as before (the owner's call of 2026-12-22: "only for those instances"; bead
    SAT-playground-d96.91). When twin_gate could not run (checker-error: its helper program is not
    built, say), the gate itself gets the time that is left.

    A proof file that is one VeriPB proof (the solver's `--veripb=1`, bead SAT-playground-m6x)
    holds the twin blocks' definitions as VeriPB rules, and goes to the gate's VeriPB check
    (VeriPB, then CakePB) whatever the run's output says.
    """
    if proof_gate.is_veripb_proof(proof):
        return proof_gate.check_unsat(cnf_path, proof, timeout=timeout)
    if REWRITTEN.search(stdout_text or ""):
        started = time.monotonic()
        verdict, _line = twin_gate.check(cnf_path, proof, timeout=timeout)
        if not verdict.startswith("checker-error"):
            return verdict
        timeout = max(1.0, timeout - (time.monotonic() - started))
    return proof_gate.check_unsat(cnf_path, proof, timeout=timeout)


def _verify_result(result: str, cnf_path: Path, odir: Path, stdout_text: str,
                   solver_timeout: int = 1800) -> str:
    """Independently check a solver answer before its scratch dir is deleted.

    SAT   -> verify_sat.py confirms the reported model satisfies every clause (partial models ok).
    UNSAT -> drat-trim replays the DRAT proof at odir/proof.out against the CNF, with a
             budget of 2x the solver's wall limit (verification runs off the timed path, so a
             slow-to-check-but-valid proof costs checker wall, not the cell's time_s; the 2x
             cap still bounds a sweep's tail and still surfaces pathological proofs as
             checker-timeout = correctness failure). A run whose formula solver 13's twin-block
             step rewrote is checked by tools/twin_gate.py, in the same budget
             (_check_refutation).
    Anything else (TIMEOUT / UNKNOWN_rc*) has nothing to check.

    Returns one of: ok | FAIL | no-proof | no-checker | checker-timeout | checker-error | skip.
    'FAIL' is a correctness bug (wrong SAT model or invalid UNSAT proof); callers must surface it.
    """
    r = (result or "").upper()
    try:
        if r in ("SAT", "SATISFIABLE"):
            model = odir / "_model.txt"
            model.write_text(stdout_text)
            p = subprocess.run([sys.executable, str(VERIFY_SAT), str(cnf_path), str(model)],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=600)
            return "ok" if p.returncode == 0 else "FAIL"
        if r in ("UNSAT", "UNSATISFIABLE"):
            # tools/proof_gate.py: drat-trim on a stock proof; with the structure
            # pass's artifacts next to it, VeriPB on the pass's proof and drat-trim
            # on the extended formula (plan section 11, 2026-10-07)
            verdict = _check_refutation(cnf_path, odir / "proof.out", stdout_text, 2 * solver_timeout)
            if verdict == "ok" or verdict in ("no-proof", "no-checker", "checker-timeout"):
                return verdict
            if verdict.startswith("checker-error"):
                return "checker-error"
            return "FAIL"
    except subprocess.TimeoutExpired:
        return "checker-timeout"
    except Exception:
        return "checker-error"
    return "skip"


def _solve_one(core: int, *args, **kwargs) -> tuple:
    """One job of seedgate() or abtest(): the solver run and the check of its answer, all on `core`.

    The work is _solve_one_on_core(). This wrapper keeps the worker thread on the job's core for the
    whole job, so the checkers it starts do not land beside another job's solver (on_own_core()).
    """
    with on_own_core(core):
        out = _solve_one_on_core(core, *args, **kwargs)
        # one more try with more memory for a run that died on memory (MEM_RETRY above); the
        # positional arguments are (solver_dir, env_extra, cnf_path, odir, timeout, mem_mb, seed)
        retry_mb, mem_mb = MEM_RETRY["mb"], args[5]
        if retry_mb and retry_mb > mem_mb and died_on_memory(out):
            if kwargs.get("kept") is not None:
                kwargs["kept"].clear()          # the kept lines are the second run's
            with MEM_RETRY["slots"]:
                again = _solve_one_on_core(core, *args[:5], retry_mb, *args[6:], **kwargs)
            with RETRIES_LOCK:
                RETRIES[str(args[3])] = {"mem_mb": mem_mb, "result": out[0], "time_s": out[1],
                                         "note": out[7], "retry_mb": retry_mb}
            return again
        return out


def _solve_one_on_core(core: int, solver_dir: str, env_extra: dict, cnf_path: Path, odir: Path,
                       timeout: int, mem_mb: int, seed: int, verify: bool = True,
                       keep: tuple = (), kept: list | None = None) -> tuple:
    """Run the solver on one (instance,seed) pinned to `core`.

    Returns (result, secs, conflicts, propagations, decisions, verified, (ticks, eliminate_resolutions,
    work), note). `note` is the stderr diagnostic of a run that panicked or aborted (a panic, an
    out-of-memory abort, an abnormal exit code behind a status line), else empty. Mirrors seedgate()'s inner run: ulimit -v address-space cap; conflicts scraped from the
    SAT_STATS_JSON stderr line (solvers 10-12) or from the `c workclock` exit line (solver 13+, which
    ignores SAT_STATS_JSON). The work-clock triple is the per-cell tick axis (CLAUDE.md 'Evaluation')
    and is NA, never 0, when the solver printed no exit line. When `verify` is set, the SAT model /
    UNSAT DRAT proof is independently checked (see _verify_result) BEFORE the per-run scratch is
    deleted; verification runs off the timed path so it does not inflate time_s. The scratch
    (multi-GB proof on hard-UNSAT) is always deleted in `finally` — left to accumulate it fills the
    disk and kills the sweep.

    kissat-CLI solvers (solver 13+) get `--seed=N`, then the arm's SAT_EXTRA_ARGS split shell-style
    (plan section 7 step 5b: every interval/effort knob is a kissat option), then the CNF and, only
    when the answer will be checked, the proof file `<odir>/proof.out` (a proof costs time and disk).

    With `keep` (a tuple of line prefixes) and a list `kept`, the solver's stdout lines that start
    with one of the prefixes are appended to `kept` (abtest's --keep-lines).
    """
    odir.mkdir(parents=True, exist_ok=True)
    # `{odir}` in an arm's value is this run's scratch directory, so a per-run
    # file such as the RL policy log (SAT_POLICY_LOG={odir}/policy.log, plan
    # step A.11) gets its own path per cell; the scratch is deleted after the
    # run, so this is for arms that need the file written, not kept.
    env_extra = {k: v.replace("{odir}", str(odir)) for k, v in env_extra.items()}
    env = {**os.environ, **env_extra, "SAT_SEED": str(seed), "SAT_STATS_JSON": "on"}
    binary = ROOT / solver_dir / "target/release/sat-solver"
    if kissat_cli(solver_dir):
        argv = [str(binary), f"--seed={seed}", *shlex.split(env.get("SAT_EXTRA_ARGS", "")),
                str(cnf_path)]
        if verify:
            argv.append(str(odir / "proof.out"))
    else:
        argv = [str(binary), str(cnf_path), str(odir)]
    cmd = ["taskset", "-c", str(core), "bash", "-c",
           f"ulimit -v {mem_mb*1024}; exec timeout {timeout} " + " ".join(shlex.quote(a) for a in argv)]
    t0 = time.time()
    try:
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               text=True, env=env, timeout=timeout + 30)
            dt = time.time() - t0
            res = next((ln.split()[1] for ln in p.stdout.splitlines() if ln.startswith("s ")), None)
            if res is None:
                res = "TIMEOUT" if p.returncode == 124 else f"UNKNOWN_rc{p.returncode}"
            js = ""
            for ln in p.stderr.splitlines():
                if '"conflicts"' in ln:
                    br = ln.find("{")
                    if br >= 0:
                        js = ln[br:]
            g = lambda k: (re.search(rf'"{k}":([0-9.eE+-]+)', js) or [None, "NA"])[1]
            wc = parse_workclock(p.stdout)
            w = lambda k: wc.get(k, "NA")
            if keep and kept is not None:
                kept.extend(ln for ln in p.stdout.splitlines() if ln.startswith(keep))
            if js:
                counts = (g("conflicts"), g("propagations"), g("decisions"))
            else:
                counts = (w("conflicts"), w("propagations"), w("decisions"))
            ver = _verify_result(res, cnf_path, odir, p.stdout, timeout) if verify else "off"
            # Always keep the stderr diagnostic: a panic or an allocation failure AFTER the status
            # line (kissat prints `s` before the model) would otherwise pass as a solve. Any status
            # line (SAT, UNSAT or UNKNOWN) followed by an abnormal exit code (kissat exits 10/20/0
            # only) is recorded as `exit rc=<n> after the status line[; <stderr reason>]` so the
            # report can class the stop: an incomplete answer is never a solve, and an UNKNOWN
            # that then crashed is not a budget stop.
            note = death_note(p.stderr)
            if res != "TIMEOUT" and not res.startswith("UNKNOWN_rc") and p.returncode not in (0, 10, 20):
                note = f"exit rc={p.returncode} after the status line" + (f"; {note}" if note else "")
            return (res, dt, *counts, ver, (w("ticks"), w("eliminate_resolutions"), w("work")), note)
        except subprocess.TimeoutExpired:
            return ("TIMEOUT", time.time() - t0, "NA", "NA", "NA", "skip", NA_WORK, "")
    finally:
        shutil.rmtree(odir, ignore_errors=True)


def abtest(args) -> int:
    """Simultaneous-start, interleaved, fair shared-core A/B (or N-way) seedgate (2026-07-03).

    Every (arm, instance, seed) run goes into ONE queue pulled by `jobs` workers, each pinned to its own
    physical core drawn from a free-core pool. Jobs are submitted interleaved as (instance, seed, arm) so
    consecutive jobs cycle the arms — an instance's arm-A and arm-B runs start within one scheduling slot
    of each other, both arms run in the SAME wall-clock window, and each arm lands on whatever core is
    free (uniform spread across all cores) so neither arm inherits a socket/thermal/turbo bias. Writes one
    gate-compatible results.tsv per arm (feed check_promotion_gate.py --multiseed) + an inline verdict.

    Mode defaults (resolved in main): --jobs 32 (physical cores 0..31 on this 36-core box; siblings idle),
    --mem-mb 16000, --timeout 1800. Conflicts are deterministic per (config,seed) and contention-immune,
    so the solved->conflicts tie-breaks stay clean even under the shared-core load; only PAR-2 is timing-
    sensitive, and the interleave keeps that fair too.
    """
    import queue
    from collections import defaultdict
    from concurrent.futures import ThreadPoolExecutor

    default_solver = (getattr(args, "solver", None) or S11)
    arms = [parse_arm(a, default_solver) for a in args.arm]
    tags = [t for t, _, _ in arms]
    if len(set(tags)) != len(tags):
        raise SystemExit(f"--arm tags must be unique (A/A noise checks are fine — just distinct tags): {tags}")
    baseline = pick_baseline(tags, args.baseline.strip())

    seeds = list(range(args.seeds))
    insts = instances(args.half if getattr(args, "half", None) else None)
    ts = time.strftime("%Y-%m-%d-%H-%M-%S")
    label = (getattr(args, "name", "") or "").strip() or ("-vs-".join(tags))[:48]
    camp = ROOT / "log" / f"abtest-{label}-{ts}"
    camp.mkdir(parents=True, exist_ok=True)

    for sd in sorted({s for _, s, _ in arms}):
        build(sd)

    tmp_ctx = tempfile.TemporaryDirectory(prefix=f"abtest-{label[:32]}-", dir=temp_parent())
    tmp_root = Path(tmp_ctx.name)
    scratch = tmp_root / "cnf"
    work_root = tmp_root / "work"
    cnf_for = materialize_cnf_instances(insts, scratch)

    # interleaved job list: (instance, seed, arm) so consecutive jobs cycle arms -> arms start together
    jobs = []
    idx = 0
    for stem in insts:
        for seed in seeds:
            for (tag, sdir, env) in arms:
                jobs.append((idx, tag, sdir, env, stem, seed))
                idx += 1

    print(f"[abtest] arms={tags} baseline={baseline} {len(insts)} inst x {len(seeds)} seeds "
          f"= {len(jobs)} runs; jobs={len(CORES)} cores={CORES[0]}..{CORES[-1]} "
          f"t={args.timeout}s m={args.mem_mb}MB tmp={tmp_root} -> {camp}", flush=True)

    # free-core pool: one physical core per running job. max_workers == len(CORES), so get() never
    # checks out more than len(CORES) cores at once and never blocks longer than a scheduling gap.
    core_pool = queue.Queue()
    for c in CORES:
        core_pool.put(c)

    # --keep-lines: the solver's stdout lines with these prefixes, one file per arm,
    # <camp>/<tag>/kept.tsv, a row per line (instance, seed, result, time_s, verified,
    # line), appended as each run ends so a long run's lines survive a crash
    keep = tuple(getattr(args, "keep_lines", None) or ())
    kept_lock = threading.Lock()
    if keep:
        for tag in tags:
            (camp / tag).mkdir(parents=True, exist_ok=True)

    try:
        def run(job):
            jidx, tag, sdir, env_extra, stem, seed = job
            core = core_pool.get()
            kept = [] if keep else None
            try:
                res, dt, cf, pr, dc, ver, wc, note = _solve_one(
                    core, sdir, env_extra, cnf_for[stem], work_root / f"{jidx}",
                    args.timeout, args.mem_mb, seed, verify=args.verify, keep=keep, kept=kept)
            finally:
                core_pool.put(core)
            note_retry(camp / tag, tag, stem, seed, work_root / f"{jidx}",
                       (res, dt, cf, pr, dc, ver, wc, note))
            if kept:
                with kept_lock, open(camp / tag / "kept.tsv", "a") as fh:
                    for ln in kept:
                        fh.write(f"{stem}\t{seed}\t{res}\t{dt:.3f}\t{ver}\t{ln.replace(chr(9), ' ')}\n")
            return (tag, stem, seed, res, dt, cf, pr, dc, ver, wc, note)

        results = []
        with ThreadPoolExecutor(max_workers=len(CORES)) as ex:
            for r in ex.map(run, jobs):
                results.append(r)
                vtag = "" if r[8] in ("ok", "off", "skip") else f" verify={r[8]}"
                print(f"  [{r[0]}] {r[1][:24]}/s{r[2]} {r[3]} {r[4]:.0f}s conf={r[5]}{vtag}", flush=True)
                if r[8] == "FAIL":
                    print(f"    *** CORRECTNESS ALERT: [{r[0]}] {r[1]}/s{r[2]} reported {r[3]} but verification "
                          f"FAILED (invalid SAT model or bad DRAT proof) — a real bug; do not trust this run.", flush=True)
    finally:
        tmp_ctx.cleanup()

    # one gate-compatible results.tsv per arm (identical schema to seedgate's, so --multiseed consumes it)
    by_arm = defaultdict(list)
    for r in results:
        by_arm[r[0]].append(r)
    arm_tsv = {}
    for tag in tags:
        adir = camp / tag
        adir.mkdir(parents=True, exist_ok=True)
        tsv = adir / "results.tsv"
        write_results_tsv(tsv, tag, [r[1:] for r in by_arm[tag]], args.timeout)
        arm_tsv[tag] = tsv

    (camp / "DONE").write_text("abtest complete\n")
    fails = [r for r in results if r[8] == "FAIL"]
    if fails:
        print("[abtest] *** VERIFICATION FAILURES: "
              + ", ".join(f"[{r[0]}]{r[1]}/s{r[2]}({r[3]})" for r in fails[:8]), flush=True)
    _ab_verdict(arm_tsv, tags, baseline, args.timeout, args.mem_mb)
    print(f"\n[abtest] DONE -> {camp}", flush=True)
    return 0


def _ab_verdict(arm_tsv: dict, tags: list[str], baseline: str, timeout: int, mem_mb: int) -> None:
    """Inline solved -> conflicts(both-solved) -> PAR-2 verdict.

    Uses the SAME compare_bench scoring the promotion gate uses (lexicographic_score /
    both_solved_conflict_totals / lexicographic_decision), so this verdict and
    check_promotion_gate.py --multiseed can never disagree. Also prints the exact gate command.
    """
    cells, score = {}, {}
    for tag in tags:
        by_cfg = compare_bench.seed_cells_by_config(compare_bench.read_seed_tsv(arm_tsv[tag]))
        cells[tag] = by_cfg.get(tag) or next(iter(by_cfg.values()), {})
        score[tag] = compare_bench.lexicographic_score(cells[tag], timeout)

    print("\n=== A/B verdict — metric: solved -> conflicts(both-solved) -> PAR-2 "
          f"(baseline: {baseline}) ===", flush=True)
    print(f"{'arm':<22} {'solved':>8} {'conf(own solved)':>18} {'PAR-2':>12}   vs baseline", flush=True)
    for tag in tags:
        s = score[tag]
        solved = f"{s['solved']}/{s['cells']}"
        conf = f"{s['conflicts_solved']:,}"
        line = f"{tag:<22} {solved:>8} {conf:>18} {s['par2']:>12.1f}"
        if tag == baseline:
            print(line + "   —  (reference)", flush=True)
            continue
        both = compare_bench.both_solved_conflict_totals(cells[tag], cells[baseline])
        decision, reason = compare_bench.lexicographic_decision(score[tag], score[baseline], both)
        verdict = {"win": "WIN", "regress": "LOSE", "tie": "tie"}.get(decision, decision)
        # Same decision the gate makes, but flag win/regress that rest ONLY on the PAR-2 tie-break
        # (solved & conflicts both tie): sub-noise timing, not a real signal — don't over-read it.
        note = "  [PAR-2 tie-break only — solved & conflicts tie; timing noise]" \
            if reason.startswith("equal solved+conflicts; PAR-2") else ""
        print(line + f"   {verdict}  ({reason}){note}", flush=True)
        contra = compare_bench.seed_contradictions(cells[tag], cells[baseline])
        if contra:
            print(f"    *** CORRECTNESS ALERT: {tag} vs {baseline} disagree SAT<->UNSAT on "
                  f"{len(contra)} cell(s): {contra[:3]} — a real bug, investigate before trusting metrics.",
                  flush=True)
    print("* conf(own solved) sums that arm's own solved cells; the WIN/LOSE decision compares conflicts "
          "only over cells BOTH arms solve (as the gate does).", flush=True)
    _print_tick_par2(cells, tags, baseline)

    for tag in tags:
        if tag == baseline:
            continue
        print(f"\ngate[{tag} vs {baseline}]: python3 tools/check_promotion_gate.py --multiseed \\\n"
              f"  --candidate {arm_tsv[tag]} \\\n  --baseline {arm_tsv[baseline]} \\\n"
              f"  --timeout {timeout} --memory-mb {mem_mb}", flush=True)


def tick_par2(cells: dict, tags: list[str]) -> tuple[dict[str, dict], int, int]:
    """Tick PAR-2 per arm on the work clock W (CLAUDE.md 'Evaluation', plan section 3.4).

    A solved cell costs its W; an unsolved cell costs twice the W it consumed before it was stopped
    (the wall limit, or the SAT_LIMIT_TICKS budget once that exists). Only cells where EVERY arm
    reported W are priced, so all arms are scored on the same cells. Returns
    ({arm: {"total", "unsolved_part", "unsolved"}}, cells priced, cells dropped for a missing line).
    The solved part is deterministic; the unsolved part under a WALL limit is not (the kill point
    depends on ticks/s), which is why it is reported separately.
    """
    keys = set.intersection(*(set(cells[t]) for t in tags)) if tags else set()
    has_w = lambda c: c.get("work", "NA") not in ("", "NA")
    priced = [k for k in sorted(keys) if all(has_w(cells[t][k]) for t in tags)]
    totals: dict[str, dict] = {}
    for t in tags:
        total = unsolved_part = 0.0
        unsolved = 0
        for k in priced:
            c = cells[t][k]
            w = float(c["work"])
            if compare_bench.is_solved(c["result"]):
                total += w
            else:
                total += 2.0 * w
                unsolved_part += 2.0 * w
                unsolved += 1
        totals[t] = {"total": total, "unsolved_part": unsolved_part, "unsolved": unsolved}
    return totals, len(priced), len(keys) - len(priced)


def _print_tick_par2(cells: dict, tags: list[str], baseline: str) -> None:
    """The deterministic axis next to wall PAR-2: solver 13's work clock, printed per arm.

    Reported, not decided on, here: the WIN/LOSE line above is the promotion gate's own rule. W is
    load-independent for solved cells; an unsolved cell under a WALL limit is priced at the W it
    reached before the kill, which does depend on ticks/s, so a strictly deterministic comparison
    needs a tick budget (SAT_LIMIT_TICKS, plan step A).
    """
    totals, priced, dropped = tick_par2(cells, tags)
    if not priced:
        print("\ntick PAR-2: unavailable (no cell has a work clock in every arm; only solver-13 "
              "binaries from plan step A' print the `c workclock` exit line)", flush=True)
        return
    print(f"\ntick PAR-2 on W = ticks + k_res x eliminate_resolutions: {priced} cells priced"
          + (f", {dropped} dropped (no work line in some arm)" if dropped else "")
          + " — solved cell = its W, unsolved cell = 2 x the W it consumed", flush=True)
    print(f"{'arm':<22} {'tick PAR-2':>16} {'unsolved part':>16} {'(cells)':>8}   vs baseline", flush=True)
    for tag in tags:
        t = totals[tag]
        line = f"{tag:<22} {t['total']:>16.4g} {t['unsolved_part']:>16.4g} {t['unsolved']:>8}"
        if tag == baseline:
            print(line + "   —  (reference)", flush=True)
        elif totals[baseline]["total"] > 0:
            print(line + f"   {t['total'] / totals[baseline]['total']:.4f}x", flush=True)
        else:
            print(line, flush=True)
    print("* the solved part of tick PAR-2 is deterministic; the unsolved part of a WALL-limited run "
          "is the W each arm reached before its kill, which moves with host load (an A/A run differs "
          "only there). A load-free comparison needs a tick budget (SAT_LIMIT_TICKS, plan step A).",
          flush=True)


def validate(args) -> int:
    """Pre-flight: run each config on a trivial CNF and report invalid-config rejections.

    The promoted default carries a web of requires/conflicts_with constraints, so some layered
    combos may be rejected by validate_runtime_support() (exit 2). Catch those here before a
    multi-hour campaign wastes a config's slot on all-ERROR rows.
    """
    matrix, ref_tag = active_matrix(args)
    build(S11)
    triv = ROOT / "log" / "_fa_validate.cnf"
    triv.write_text("p cnf 2 2\n1 -2 0\n2 0\n")
    bad = []
    for tag, solver_dir, env_extra in matrix:
        if solver_dir != S11:
            continue
        out = ROOT / "log" / "_fa_validate_out"
        proc = subprocess.run(
            [str(ROOT / solver_dir / "target/release/sat-solver"), str(triv), str(out)],
            cwd=ROOT, env={**os.environ, **env_extra},
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        ok = proc.returncode in (0, 10, 20)   # 0/SAT/UNSAT exit conventions
        flag = "OK " if ok else "BAD"
        msg = ""
        if not ok:
            inv = [l for l in proc.stderr.splitlines() if "Invalid config" in l or "must" in l]
            msg = (inv[0] if inv else f"exit={proc.returncode}")
            bad.append((tag, msg))
        print(f"  [{flag}] {tag:22s} {' '.join(f'{k}={v}' for k,v in sorted(env_extra.items()))}"
              + (f"   -> {msg}" if msg else ""), flush=True)
    print(f"\n{len(matrix)} configs checked; {len(bad)} invalid.", flush=True)
    if bad:
        print("INVALID:", ", ".join(t for t, _ in bad), flush=True)
        return 1
    print("all configs valid", flush=True)
    return 0


def selftest() -> int:
    """Checks of the harness's own plumbing, in a few seconds; no benchmark is run.

    Checked: a process started inside on_own_core() may run only on the hardware threads of its job's
    core; the worker thread gets its mask back and the main thread is never confined; with a core's
    second thread handed out as a core of its own, each job keeps to its own thread; and end to end,
    through _solve_one() on a tiny formula with the current solver, that the answer check starts on
    the job's core.
    """
    global CORES, _verify_result
    from concurrent.futures import ThreadPoolExecutor
    if not hasattr(os, "sched_setaffinity"):
        print("selftest: this system has no thread affinity; nothing to check")
        return 0
    probe = [sys.executable, "-c", "import os; print(','.join(str(c) for c in sorted(os.sched_getaffinity(0))))"]

    def child_cpus() -> set:
        out = subprocess.run(probe, stdout=subprocess.PIPE, text=True, check=True).stdout
        return {int(c) for c in out.strip().split(",")}

    def job(core: int) -> tuple:
        before = os.sched_getaffinity(0)
        with on_own_core(core):
            inside = child_cpus()            # what a checker started by this job gets
        return core, inside, before, os.sched_getaffinity(0)

    main_before = os.sched_getaffinity(0)
    saved_cores, saved_verify = CORES, _verify_result
    try:
        CORES = numa_balanced_cores(2)
        with ThreadPoolExecutor(max_workers=len(CORES)) as ex:
            for core, inside, before, after in ex.map(job, CORES):
                assert inside == job_cpus(core) and core in inside, (core, inside, job_cpus(core))
                assert inside <= core_threads(core), f"a child of the job on {core} may run on {sorted(inside)}"
                assert after == before, f"the worker thread of the job on {core} did not get its mask back"
        assert os.sched_getaffinity(0) == main_before, "the main thread was confined"
        assert not _PIN_WARNED.is_set(), "the mask of a job core could not be set"
        # more jobs than physical cores: a core's second thread is a job core of its own
        pair = sorted(core_threads(CORES[0]))
        if len(pair) == 2:
            CORES = pair
            assert job_cpus(pair[0]) == {pair[0]} and job_cpus(pair[1]) == {pair[1]}, (pair, job_cpus(pair[0]))
        # end to end: the place where the answer is checked runs on the job's core
        CORES = numa_balanced_cores(2)
        seen = {}

        def probe_check(result, cnf_path, odir, stdout_text, solver_timeout=1800):
            seen[threading.get_ident()] = child_cpus()
            return "ok"

        solver_dir = current_solver()
        if (ROOT / solver_dir / "target/release/sat-solver").is_file():
            _verify_result = probe_check
            with tempfile.TemporaryDirectory(prefix="ablation-selftest-") as tmp:
                cnf = Path(tmp) / "t.cnf"
                cnf.write_text("p cnf 2 2\n1 2 0\n-1 0\n")

                def solve(core: int) -> tuple:
                    r = _solve_one(core, solver_dir, {}, cnf, Path(tmp) / f"w{core}", 20, 2000, 0, verify=True)
                    return core, r[0], r[5], seen.get(threading.get_ident())

                with ThreadPoolExecutor(max_workers=len(CORES)) as ex:
                    for core, res, ver, cpus in ex.map(solve, CORES):
                        assert res in ("SAT", "SATISFIABLE") and ver == "ok", (core, res, ver)
                        assert cpus == job_cpus(core), f"the check of the job on {core} could run on {cpus}"
            end_to_end = f"the answer check of a real run starts on its job's core ({solver_dir})"
        else:
            end_to_end = f"no built solver in {solver_dir}, the end-to-end check was skipped"
        # which checker a refutation goes to: tools/twin_gate.py only when the run's output says the
        # twin-block step rewrote the formula, and the plain gate when twin_gate could not run
        saved_gates = twin_gate.check, proof_gate.check_unsat
        try:
            asked = []
            twin_says = ["ok"]

            def fake_twin(cnf, proof, timeout=0, workdir=None):
                asked.append(("twin", timeout))
                return twin_says[0], ""

            def fake_plain(cnf, proof, timeout=0, **kw):
                asked.append(("plain", timeout))
                return "FAIL:the plain gate"

            twin_gate.check, proof_gate.check_unsat = fake_twin, fake_plain
            unsat = "s UNSATISFIABLE\n"
            line = "c factortwin status=%s size=3 read=120 candidates=2 rounds=1 blocks=%d removed=0\n" + unsat
            wrote = line % ("rewritten", 12)
            for text, says, want, order in (
                    (wrote, "ok", "ok", ["twin"]),
                    (wrote, "checker-timeout", "checker-timeout", ["twin"]),
                    (wrote, "FAIL:drat-trim rejected the proof", "FAIL", ["twin"]),
                    (wrote, "checker-error:twin-check ()", "FAIL", ["twin", "plain"]),
                    (line % ("limit where=classes", 3), "ok", "ok", ["twin"]),   # cut after a round
                    (line % ("limit where=verify", 0), "ok", "FAIL", ["plain"]),
                    (line % ("none where=share", 0), "ok", "FAIL", ["plain"]),
                    (line % ("report", 0), "ok", "FAIL", ["plain"]),
                    (unsat, "ok", "FAIL", ["plain"])):
                asked.clear()
                twin_says[0] = says
                got = saved_verify("UNSATISFIABLE", Path("x.cnf"), Path("."), text, 100)
                assert got == want and [a[0] for a in asked] == order, (text, says, got, asked)
                assert asked[0][1] == 200 and all(199 <= a[1] <= 200 for a in asked), asked
        finally:
            twin_gate.check, proof_gate.check_unsat = saved_gates
        # one more try with more memory: a stand-in solver that dies as a solver does on a failed
        # allocation while its address-space limit is under 20 GB, and answers above it
        saved_retry = dict(MEM_RETRY)
        try:
            with tempfile.TemporaryDirectory(prefix="ablation-selftest-") as tmp:
                standin = Path(tmp) / "13-standin"
                (standin / "target/release").mkdir(parents=True)
                exe = standin / "target/release/sat-solver"
                exe.write_text("#!/bin/bash\n"
                               "limit=$(ulimit -v)\n"
                               "if [ \"$limit\" != unlimited ] && [ \"$limit\" -lt 20000000 ]; then\n"
                               "  echo 'memory allocation of 1 bytes failed' >&2; kill -ABRT $$\n"
                               "fi\n"
                               "echo 's SATISFIABLE'; echo 'v 1 0'; exit 10\n")
                exe.chmod(0o755)
                cnf = Path(tmp) / "t.cnf"
                cnf.write_text("p cnf 1 1\n1 0\n")
                core = CORES[0]
                MEM_RETRY["mb"], MEM_RETRY["slots"] = 0, threading.BoundedSemaphore(1)
                dead = _solve_one(core, str(standin), {}, cnf, Path(tmp) / "w0", 20, 16000, 0, verify=False)
                assert died_on_memory(dead) and dead[0].startswith("UNKNOWN_rc"), dead
                assert not note_retry(Path(tmp), "t", "cell", 0, Path(tmp) / "w0", dead), "a retry with the option off"
                MEM_RETRY["mb"] = 30000
                kept = ["a line of the first run"]
                again = _solve_one(core, str(standin), {}, cnf, Path(tmp) / "w1", 20, 16000, 0, verify=False,
                                   keep=("s ",), kept=kept)
                assert again[0] == "SATISFIABLE" and again[7] == "", again
                assert kept == ["s SATISFIABLE"], f"the kept lines are the second run's: {kept}"
                assert note_retry(Path(tmp), "t", "cell", 0, Path(tmp) / "w1", again), "the retry was not recorded"
                rows = list(csv.DictReader(open(Path(tmp) / "retries.tsv"), delimiter="\t"))
                assert len(rows) == 1 and rows[0]["first_mem_mb"] == "16000" and rows[0]["retry_mem_mb"] == "30000" \
                    and rows[0]["first_result"].startswith("UNKNOWN_rc") and rows[0]["result"] == "SATISFIABLE" \
                    and "memory allocation" in rows[0]["first_note"], rows
                # a run that already has the larger limit is not run again
                MEM_RETRY["mb"] = 16000
                once = _solve_one(core, str(standin), {}, cnf, Path(tmp) / "w2", 20, 16000, 0, verify=False)
                assert died_on_memory(once) and not RETRIES, (once, RETRIES)
        finally:
            MEM_RETRY.update(saved_retry)
    finally:
        CORES, _verify_result = saved_cores, saved_verify
    print(f"selftest ok: a job's processes keep to its core's threads "
          f"({', '.join(f'{c}: {sorted(core_threads(c))}' for c in numa_balanced_cores(2))}); {end_to_end}; "
          f"a run that dies on memory is run once more with the larger limit and recorded; "
          f"a refutation goes to tools/twin_gate.py after a block rewriting and to tools/proof_gate.py otherwise")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--selftest", action="store_true",
                    help="check the harness's own plumbing (each job's checkers stay on its core) and exit")
    ap.add_argument("--stage1", action="store_true")
    ap.add_argument("--stage2", action="store_true")
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--validate", action="store_true")
    ap.add_argument("--sweep2", action="store_true", help="use the CONFIGS_V2 matrix (new-default combos)")
    ap.add_argument("--seedgate", action="store_true",
                    help="multi-seed per-(config,instance,seed) sweep -> gate TSV "
                         "(use with --configs <tag> from CONFIG_MAP, or --env 'K=V,...' ad-hoc)")
    ap.add_argument("--seeds", type=int, default=10, help="seeds for --seedgate (default 10)")
    ap.add_argument("--half", default="", help="restrict --seedgate to 'easy' or 'hard' half")
    ap.add_argument("--verify", action=argparse.BooleanOptionalAction, default=True,
                    help="independently verify each answer before deleting its scratch: SAT models via "
                         "tools/verify_sat.py, UNSAT DRAT proofs via tools/proof_gate.py (drat-trim, and "
                         "VeriPB for the structure passes' part), or via tools/twin_gate.py for a run whose "
                         "formula the twin-block step rewrote; records a 'verified' TSV "
                         "column and flags FAILs. --no-verify skips it for max throughput (default: on).")
    ap.add_argument("--suite", default=None,
                    help="benchmark suite for --seedgate/--arm: a name ('sat-comp-2025-medium'), a "
                         "repo-relative path, or absolute path (default: profile20; also SAT_ABLATION_SUITE). "
                         "Suites without a selection.csv are enumerated from their .cnf.xz files, so --half "
                         "is profile20-only.")
    ap.add_argument("--env", default=None,
                    help="ad-hoc --seedgate config without editing CONFIG_MAP: 'SAT_X=on,SAT_Y=2' "
                         "(''=solver default). A/B it against --env '' (baseline). Pair with --tag.")
    ap.add_argument("--solver", default=None,
                    help="solver dir for --env --seedgate (default: current solver)")
    ap.add_argument("--tag", default="", help="label for an --env --seedgate run (output dir + gate TSV)")
    ap.add_argument("--configs", default="")
    ap.add_argument("--arm", action="append", default=None, metavar="TAG:ENV",
                    help="A/B arm 'tag:SAT_X=on,SAT_Y=2' (':' with empty env = solver default), or a "
                         "bare CONFIG_MAP tag. Repeat for N-way. Triggers a simultaneous-start, "
                         "interleaved, fair shared-core seedgate across all arms (defaults: 32 cores, "
                         "16GB/job, 1800s; one gate-compatible results.tsv per arm + inline verdict).")
    ap.add_argument("--name", default="",
                    help="label for an --arm run's directory, log/abtest-<name>-<timestamp> (default: the arm "
                         "tags joined by -vs-, cut to 48 chars; unreadable for a many-arm sweep)")
    ap.add_argument("--baseline", default="",
                    help="arm tag used as the A/B reference (default: an arm named "
                         "base/baseline/default/prev/previous, else the last --arm).")
    ap.add_argument("--keep-lines", action="append", default=None, metavar="PREFIX",
                    help="with --arm: keep the solver's stdout lines that start with PREFIX "
                         "(repeatable, e.g. 'c workclock '), in <run>/<arm>/kept.tsv, one row per line "
                         "(instance, seed, result, time_s, verified, line), appended as each run ends.")
    # None => resolve per mode below: A/B (--arm) wants 32 cores / 16GB / 30min; other modes keep 4/14000/300.
    ap.add_argument("--timeout", type=int, default=None)
    ap.add_argument("--mem-mb", type=int, default=None)
    ap.add_argument("--mem-retry-mb", type=int, default=None,
                    help="with --arm or --seedgate: a run that dies on memory under --mem-mb is run once "
                         "more under this limit, and the cell's row is the second run's (the first run "
                         "goes to retries.tsv). Default 30000 with --arm, the SAT Competition's limit "
                         "(the owner's decision of 2026-11-27); 0 turns it off.")
    ap.add_argument("--mem-retry-jobs", type=int, default=4,
                    help="at most this many second tries run at the same time (default 4)")
    ap.add_argument("--jobs", type=int, default=None)
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    global SUITE, SELECTION
    SUITE = resolve_suite(args.suite or os.environ.get("SAT_ABLATION_SUITE"))
    SELECTION = SUITE / "selection.csv"
    if not SUITE.is_dir():
        ap.error(f"--suite {SUITE} is not a directory")
    arm_mode = bool(args.arm)
    if args.keep_lines and not arm_mode:
        ap.error("--keep-lines needs --arm")
    if args.keep_lines and not all(args.keep_lines):
        ap.error("--keep-lines needs a non-empty prefix")
    timeout_explicit = args.timeout is not None
    if args.jobs is None:
        args.jobs = 32 if arm_mode else 4
    if args.mem_mb is None:
        args.mem_mb = 16000 if arm_mode else 14000
    if args.mem_retry_mb is None:
        args.mem_retry_mb = 30000 if arm_mode else 0
    if args.mem_retry_mb < 0 or args.mem_retry_jobs < 1:
        ap.error("--mem-retry-mb is 0 or a limit in MB, --mem-retry-jobs at least 1")
    MEM_RETRY["mb"] = args.mem_retry_mb
    MEM_RETRY["slots"] = threading.BoundedSemaphore(args.mem_retry_jobs)
    if args.timeout is None:
        args.timeout = 1800 if arm_mode else 300
    preflight(args)
    if arm_mode:
        return abtest(args)
    if args.seedgate:
        if not args.configs and args.env is None:
            ap.error("--seedgate requires --configs <tag> OR --env 'KEY=VAL,...' (ad-hoc); "
                     "for A/B across configs use --arm TAG:ENV (repeatable)")
        if not timeout_explicit:
            args.timeout = 900   # seedgate default: 15min — long enough for the hard-10 headroom
        return seedgate(args)
    if args.validate:
        return validate(args)
    if args.smoke:
        return smoke(args)
    if args.stage1:
        return stage1(args)
    if args.stage2:
        if not args.configs:
            ap.error("--stage2 requires --configs tag1,tag2,...")
        if not timeout_explicit:
            args.timeout = 900
        return stage2(args)
    ap.error("one of --smoke / --stage1 / --stage2 required")


if __name__ == "__main__":
    sys.exit(main())
