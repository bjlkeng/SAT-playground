#!/usr/bin/env python3
"""pair_pass_check.py — the pairing pass in the solver beside the tool it was
ported from (bead SAT-playground-d96.17, 2026-12-02).

The pass (solver/13-kissat-rs/src/structpair.rs, --structpair=1) refutes a
formula by "things that pair up, and an odd number of them". It is a port of
tools/pair-parity (Rust; the analysis) and tools/pair_parity.py (the proof).
This tool runs the solver with the pass and the Rust tool on the same file,
and compares what each says, count for count:

    status, variables, clauses, root_units, rounds, failed, exclusions,
    demands, groups, largest_group, picked, picked_sizes,
    and the tool's `work` against the pass's `watched` (both count the
    watched clauses that propagation looked at).

With --proof the solver also writes its proof, tools/proof_gate.py checks
every UNSATISFIABLE answer, and where both refute (and the pass runs alone in
the stage) the pass's proof file is compared, byte for byte, with the proof
tools/pair_parity.py writes from what the Rust tool found.

    python3 tools/pair_pass_check.py run --solver BIN --out DIR [--tool BIN]
        [--proof] [--defaults] [--ticks K] [--conflicts N] [--jobs N]
        [--cores LIST] [--timeout S] [--gate-timeout S] [--mem-mb MB] CNF...
    python3 tools/pair_pass_check.py selftest --solver BIN [--tool BIN] [--cores LIST]

How a formula is run. Its two runs get two cores of their own (neighbours in
--cores) and are started at the same moment. --jobs is the number of
formulas at a time (two cores each, default 1). The solver runs with the
pass alone in the structure stage (every other pass and engine off), or with
--defaults as shipped plus the pass. The search is not what is compared, so
it gets a conflict limit (--conflicts, 0 by default: it stops before its
first conflict; -1 for none). --ticks sets the pass's work limit
(--structpairticks, in thousands of ticks; the solver's default when left
out). Both runs are under a memory limit (--mem-mb, 16,000 by default, the
repo's cap) and every process is in a group of its own: at a time limit the
whole group is stopped before its core is given to the next run.

The verdict on a formula:
  same             both ran to their end and every count is equal
  DIFFERENT        both ran to their end and something differs (a problem)
  pass-early       the pass ended before its result (its work limit, no
                   room, a stop): the counts it reached are compared
  tool-early       the tool ran into a limit of its own: the counts it
                   reached are compared
  no-comparison    one of the two runs has no line to compare (the run's
                   status says why)

What counts as a problem (exit code 1): DIFFERENT, or a count that differs
where one ended early; a solver run that ends without an answer and without
reaching the time limit, or whose exit code does not fit its answer; an
UNKNOWN when the search was given no limit; a SAT answer whose model does
not satisfy the input (tools/verify_sat.py, always); a tool run that fails;
a pass that says `refuted` in a run that does not answer UNSATISFIABLE; a
proof that fails the gate; a proof that differs from the tool's; a pass
whose own check failed (`check-failed`) or whose proof could not be written.
A run stopped by the time limit is reported as TIMEOUT and is no problem by
itself; a memory-out of the solver is reported as MEMOUT and is one.

Files. DIR must be new or empty. Each input's files in DIR carry the input's
own file name (without .cnf and the compression's ending); a second input of
the same name gets a number. The table is DIR/table.tsv.

When the tool itself is stopped (SIGTERM, SIGINT), it stops every solver and
checker it started before it exits. The 2026 suite is never read.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import lzma
import os
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GATE = ROOT / "tools" / "proof_gate.py"
VERIFY_SAT = ROOT / "tools" / "verify_sat.py"
DEFAULT_TOOL = ROOT / "tools" / "pair-parity" / "target" / "release" / "pair-parity"
# the solver's options for "the pass alone in the stage": every other pass
# and engine of the shipped defaults off (tests/common/mod.rs, STOCK_PATH)
STOCK_PATH = ["--structsym=0", "--structparity=0", "--structcount=0", "--structarith=0", "--structsort=0",
              "--structdiv=0", "--structdd=0", "--gauss=0", "--card=0", "--structpoints=0", "--freewalk=0",
              "--ctlsplit=0", "--structarithunfuse=0", "--structkara=0", "--factorsize=5", "--factoreffort=50", "--structpair=0", "--carddemand=0", "--structmatch=0", "--structplanes=0", "--structenum=0", "--structenumwide=0", "--gausssubsumed=0", "--structparts=0", "--structexcl=0", "--factortwin=0", "--structpartscut=0", "--freewalkswap=0", "--carddemandcover=0", "--structrelax=0", "--structtensor=0", "--structpartsequiv=0", "--freewalkrel=0", "--structdouble=0", "--structmatchtight=0", "--structmatchlift=0", "--structcancel=0", "--structexclclique=0"]
# what both lines count, in the order of the line
COUNTS = ("clauses", "root_units", "rounds", "failed", "exclusions", "demands", "groups", "largest_group",
          "picked", "picked_sizes")
WHOLE = ("refuted", "root-conflict", "none")
FIELDS = ("cell", "verdict", "pass_status", "pass_where", "tool_status", "tool_where", "run", "exit", "vars") + COUNTS + (
    "proof_lines", "pass_work", "watched", "tool_work", "differs", "model", "pbp_bytes", "gate", "proof_same",
    "files", "input")
EXIT_OF = {"SATISFIABLE": 10, "UNSATISFIABLE": 20, "UNKNOWN": 0}
KILL_GRACE_S = 10


def parse_cores(text: str) -> list:
    out = []
    for part in text.split(","):
        if "-" in part:
            a, b = part.split("-")
            out.extend(range(int(a), int(b) + 1))
        else:
            out.append(int(part))
    return out


def file_stem(path: str) -> str:
    name = os.path.basename(path)
    for end in (".xz", ".gz", ".cnf"):
        if name.endswith(end):
            name = name[: -len(end)]
    return name


def cell_name(path: str) -> str:
    """The short name for the screen (the benchmark's hash prefix left out)."""
    return re.sub(r"^[0-9a-f]{32}-", "", file_stem(path))


def file_names(cnfs: list) -> list:
    """One name per input for its files in the output folder, no two alike:
    the input's own file name, with a number when it was taken already."""
    used, names = set(), []
    for path in cnfs:
        stem = file_stem(path) or "input"
        name, k = stem, 1
        while name in used:
            k += 1
            name = f"{stem}~{k}"
        used.add(name)
        names.append(name)
    return names


def refuse_holdout(path: str) -> None:
    """The 2026 suite is held out: told by where the file really is."""
    if "sat-comp-2026" in Path(os.path.realpath(path)).parts:
        raise SystemExit(f"{path}: the 2026 suite is held out and is never read")


def header_vars(path: str):
    """The variable count of the file's `p cnf` line, or None."""
    op = lzma.open if path.endswith(".xz") else gzip.open if path.endswith(".gz") else open
    try:
        with op(path, "rt", errors="replace") as f:
            for line in f:
                if line.startswith("p"):
                    return int(line.split()[2])
                if line and line[0] not in "c%\n":
                    return None
    except (OSError, ValueError, IndexError, lzma.LZMAError):
        return None
    return None


# every process started and not yet waited for, so that a signal to this
# tool can stop them all (each is in a session of its own)
ACTIVE: set = set()
ACTIVE_LOCK = threading.Lock()
STOPPING = False


def stop_all(signum, _frame) -> None:
    """The tool is being stopped: stop every group it started, then exit."""
    global STOPPING
    with ACTIVE_LOCK:
        STOPPING = True
        procs = list(ACTIVE)
    for sig in (signal.SIGTERM, signal.SIGKILL):
        for proc in procs:
            try:
                os.killpg(proc.p.pid, sig)
            except ProcessLookupError:
                pass
        end = time.time() + KILL_GRACE_S
        while time.time() < end:
            alive = False
            for proc in procs:
                proc.p.poll()
                try:
                    os.killpg(proc.p.pid, 0)
                    alive = True
                except ProcessLookupError:
                    pass
            if not alive:
                break
            time.sleep(0.05)
    try:
        sys.stdout.flush()
    finally:
        os._exit(128 + signum)


class Proc:
    """One command in a process group of its own, under a memory limit (none
    when `mem_mb` is None), with its output in files. `wait` returns (exit
    code, seconds, timed out); at the time limit the whole group is stopped
    before `wait` returns."""

    def __init__(self, cmd: list, stdout: str, stderr: str, mem_mb, env=None):
        inner = "exec " + " ".join(shlex.quote(str(a)) for a in cmd)
        if mem_mb is not None:
            inner = f"ulimit -v {mem_mb * 1024}; " + inner
        self.out, self.err = open(stdout, "w"), open(stderr, "w")
        with ACTIVE_LOCK:
            if STOPPING:
                raise RuntimeError("the tool is being stopped")
            self.start = time.time()
            self.p = subprocess.Popen(["bash", "-c", inner], stdout=self.out, stderr=self.err, env=env, start_new_session=True)
            ACTIVE.add(self)

    def stop_group(self) -> None:
        for sig in (signal.SIGTERM, signal.SIGKILL):
            try:
                os.killpg(self.p.pid, sig)
            except ProcessLookupError:
                return
            end = time.time() + KILL_GRACE_S
            while time.time() < end:
                try:
                    os.killpg(self.p.pid, 0)
                except ProcessLookupError:
                    return
                self.p.poll()
                time.sleep(0.05)

    def wait(self, timeout: float) -> tuple:
        timed_out = False
        try:
            self.p.wait(timeout=max(0.0, self.start + timeout - time.time()))
        except subprocess.TimeoutExpired:
            timed_out = True
        seconds = time.time() - self.start
        if timed_out:
            # the leader is still there, so the group's number is its own:
            # stop every process in it, the checkers a gate started included
            self.stop_group()
        self.p.wait()
        with ACTIVE_LOCK:
            ACTIVE.discard(self)
        self.out.close()
        self.err.close()
        return self.p.returncode, seconds, timed_out


def together(procs: list, timeout: float) -> list:
    """Wait for processes that were started together; each one's own time."""
    results = [None] * len(procs)

    def wait(i):
        results[i] = procs[i].wait(timeout)

    threads = [threading.Thread(target=wait, args=(i,)) for i in range(len(procs))]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    return results


def line_fields(text: str, prefix: str):
    """The key=value fields of the last line that starts with `prefix`, or
    None when there is no such line."""
    lines = [l for l in text.splitlines() if l.startswith(prefix)]
    if not lines:
        return None
    return dict(kv.split("=", 1) for kv in lines[-1][len(prefix):].split() if "=" in kv)


def read_solver(base: str, code, timed_out: bool, budget: bool) -> tuple:
    """(how the run ended, the pass's fields or None). The run ended as
    TIMEOUT, MEMOUT, an answer that fits its exit code, or ERROR(...)."""
    text = open(base + ".pass.out", errors="replace").read()
    err = open(base + ".pass.err", errors="replace").read()
    answer = re.search(r"^s (\w+)", text, re.M)
    if timed_out:
        # first of all: what was printed before the limit may be cut short
        run = "TIMEOUT"
    elif "memory allocation of" in err or (not answer and "c room-failed" in text):
        run = "MEMOUT"
    elif answer and answer.group(1) in EXIT_OF and EXIT_OF[answer.group(1)] == code and (answer.group(1) != "UNKNOWN" or budget):
        run = answer.group(1)
    else:
        # no answer and no time limit, an exit code that does not fit the
        # answer, or an UNKNOWN with no limit to explain it
        run = f"ERROR(exit {code}" + (f", s {answer.group(1)}" if answer else ", no answer") + ")"
    return run, line_fields(text, "c structpair ")


def read_tool(base: str, code, timed_out: bool) -> tuple:
    """(how the tool's run ended: ok, TIMEOUT or ERROR(...); its fields or None)."""
    text = open(base + ".tool.out", errors="replace").read()
    fields = line_fields(text, "c pairparity ")
    if timed_out:
        return "TIMEOUT", None
    if code != 0 or fields is None:
        return f"ERROR(exit {code}" + ("" if fields else ", no line") + ")", None
    return "ok", fields


# Two counts can stand in a line before the step that makes them is over:
#   root_units  the tool writes it before it looks at its clock, so a tool
#               that ran out of time in its first propagation shows how far
#               that came (tools/pair-parity/src/main.rs, `analyse`);
#   rounds      written after every round of setting literals, by the tool
#               and by the pass; a run cut in a later round shows the rounds
#               it had finished.
# Where the run was cut does not say whether the step was over (the tool's cap
# of stored entries falls inside the first step and is reported as
# `where=exclusions`). A later count in the same line does: `rounds` is
# written only after the first propagation, `failed` only when the setting of
# literals has ended. Every other count is written once, when its step ends
# (`analyse` in both sources), so it is a result wherever it stands.
OPEN_UNTIL = {"root_units": ("rounds", "failed"), "rounds": ("failed",)}


def settled(fields, name) -> bool:
    """Is the count `name` of this line a result (its step was over)?"""
    if fields.get("status") in WHOLE:
        return True
    later = OPEN_UNTIL.get(name)
    return later is None or any(fields.get(k) is not None for k in later)


def compare(pass_fields, tool_fields, declared) -> tuple:
    """(verdict, the names of the fields that differ). Both whole: every
    count. One ended early: the counts both reached. `declared` is the
    variable count of the file's `p cnf` line: the tool counts the declared
    variables, the pass the ones the formula uses."""
    if pass_fields is None or tool_fields is None:
        return "no-comparison", []
    ps, ts = pass_fields.get("status", ""), tool_fields.get("status", "")
    differs = []
    pv, tv = pass_fields.get("vars"), tool_fields.get("vars")
    if pv is not None and tv is not None and pv != tv:
        # (a header that declares more variables than the formula uses)
        if not (declared is not None and str(declared) == tv and pv.isdigit() and int(pv) < declared):
            differs.append("vars")
    whole = ps in WHOLE and ts in WHOLE
    if whole and ps != ts:
        differs.append("status")
    for name in COUNTS:
        # a count a line can show before its step is over is how far that run
        # came, not a result: compared only where both runs were past it
        if not (settled(pass_fields, name) and settled(tool_fields, name)):
            continue
        a, b = pass_fields.get(name), tool_fields.get(name)
        if a is None and b is None:
            continue
        if a is None or b is None:
            # one came further than the other: a difference only when both
            # ran to their end
            if whole:
                differs.append(name)
            continue
        if a != b:
            differs.append(name)
    if whole:
        # the tool's `work` is the pass's `watched`: watch entries looked at
        if pass_fields.get("watched") != tool_fields.get("work"):
            differs.append("watched")
        return ("DIFFERENT" if differs else "same"), differs
    if ps not in WHOLE and ps:
        return "pass-early", differs
    if ts not in WHOLE and ts:
        return "tool-early", differs
    return "no-comparison", differs


def tool_proof(dump: str, clauses: int, declared_or_used: int, out: str) -> bool:
    """Write the proof tools/pair_parity.py writes for what the Rust tool
    found (its dump) to `out`. False when the dump holds no picked group."""
    sys.path.insert(0, str(ROOT / "tools"))
    import pair_parity  # noqa: E402
    facts, groups = pair_parity.read_dump(dump, declared_or_used)
    if groups is None:
        return False
    pair_parity.write_proof(out, clauses, facts, groups)
    return True


def run_cell(cores: tuple, solver: str, tool: str, cnf: str, name: str, out: str, opts) -> dict:
    cell = cell_name(cnf)
    base = os.path.join(out, name)
    # (no work limit of the environment's is passed on: the conflict limit
    # is the search's only one)
    env = {k: v for k, v in os.environ.items() if k not in ("SAT_LIMIT_TICKS", "SAT_STRUCT_DEBUG")}
    cmd = ["taskset", "-c", str(cores[0]), solver] + ([] if opts.defaults else STOCK_PATH) + ["--structpair=1"]
    if opts.ticks is not None:
        cmd.append(f"--structpairticks={opts.ticks}")
    budget = opts.conflicts >= 0
    if budget:
        cmd.append(f"--conflicts={opts.conflicts}")
    cmd.append(cnf)
    if opts.proof:
        cmd.append(base + ".drat")
    tool_cmd = ["taskset", "-c", str(cores[1]), tool, cnf, "--seconds", str(int(opts.timeout)), "--dump", base + ".dump"]
    procs = [Proc(cmd, base + ".pass.out", base + ".pass.err", opts.mem_mb, env),
             Proc(tool_cmd, base + ".tool.out", base + ".tool.err", opts.mem_mb, env)]
    # (the tool has the time limit as its own budget; the outer limit is a
    # little past it, so that the tool can say `limit` itself)
    (pcode, _ps, ptimed), (tcode, _ts, ttimed) = together(procs, opts.timeout + 60)
    run, pf = read_solver(base, pcode, ptimed, budget)
    tool_run, tf = read_tool(base, tcode, ttimed)
    row = dict.fromkeys(FIELDS, "")
    row.update(cell=cell, run=run, exit=str(pcode), files=name, input=cnf)
    problems = []
    if run.startswith("ERROR") or run == "MEMOUT":
        problems.append(f"the solver's run ended as {run}")
    if tool_run.startswith("ERROR"):
        problems.append(f"the tool's run ended as {tool_run}")
    if pf is None and run not in ("TIMEOUT", "MEMOUT") and not run.startswith("ERROR"):
        problems.append("the solver printed no line of the pass")
    verdict, differs = compare(pf, tf, header_vars(cnf))
    row.update(verdict=verdict, differs=",".join(differs))
    if differs:
        problems.append(f"the pass and the tool differ in {', '.join(differs)}")
    if pf:
        row.update(pass_status=pf.get("status", ""), pass_where=pf.get("where", ""), vars=pf.get("vars", ""),
                   proof_lines=pf.get("proof_lines", ""), pass_work=pf.get("work", ""), watched=pf.get("watched", ""))
        for k in COUNTS:
            row[k] = pf.get(k, "")
        if pf.get("status") in ("check-failed", "proof-failed"):
            problems.append(f"the pass says {pf['status']} (where: {pf.get('where', '?')})")
        if pf.get("status") == "refuted" and run != "UNSATISFIABLE":
            problems.append(f"the pass says refuted and the run ended as {run}")
    if tf:
        row.update(tool_status=tf.get("status", ""), tool_where=tf.get("where", ""), tool_work=tf.get("work", ""))
    elif tool_run != "ok":
        row["tool_status"] = tool_run
    # a SAT answer counts only with a model that satisfies the input
    if run == "SATISFIABLE":
        plain = cnf
        if cnf.endswith(".xz"):
            plain = base + ".cnf"
            with open(plain, "wb") as f:
                subprocess.run(["xz", "-dc", cnf], stdout=f, check=True)
        check = Proc(["taskset", "-c", str(cores[0]), sys.executable, str(VERIFY_SAT), plain, base + ".pass.out"],
                     base + ".model", base + ".model.err", None)
        code, _s, timed = check.wait(opts.gate_timeout)
        row["model"] = "checker-timeout" if timed else ("ok" if code == 0 else "FAIL")
        if row["model"] != "ok":
            problems.append(f"the model check says {row['model']}")
    if opts.proof:
        pbp = base + ".drat.pbp"
        if os.path.exists(pbp):
            row["pbp_bytes"] = str(os.path.getsize(pbp))
        if run == "UNSATISFIABLE":
            gate = Proc(["taskset", "-c", str(cores[0]), sys.executable, str(GATE), cnf, base + ".drat", "--timeout", str(opts.gate_timeout)],
                        base + ".gate", base + ".gate.err", None)
            # the gate has a limit per stage; the outer one covers all of them
            code, _s, timed = gate.wait(4 * opts.gate_timeout + 600)
            lines = open(base + ".gate", errors="replace").read().strip().splitlines()
            row["gate"] = "checker-timeout" if timed else (lines[-1] if lines else f"no output (exit {code})")
            if row["gate"] != "ok":
                problems.append(f"the gate says {row['gate']}")
        # the pass's proof against the tool's, where both refute and the
        # pass's lines are the only ones in the stage's file
        if pf and tf and pf.get("status") == "refuted" and tf.get("status") == "refuted" and not opts.defaults:
            theirs = base + ".tool.pbp"
            try:
                made = tool_proof(base + ".dump", int(pf["clauses"]), int(tf["vars"]), theirs)
            except (SystemExit, OSError, ValueError) as e:
                made = False
                problems.append(f"the tool's dump cannot be read ({e})")
            if made and os.path.exists(pbp):
                same = open(pbp, "rb").read() == open(theirs, "rb").read()
                row["proof_same"] = "yes" if same else "NO"
                if not same:
                    problems.append("the pass's proof is not the tool's proof")
            elif made:
                row["proof_same"] = "NO"
                problems.append("the pass says refuted and left no proof file")
    row["_problems"] = problems
    return row


def run_cells(solver: str, tool: str, cnfs: list, out: str, opts) -> tuple:
    for cnf in cnfs:
        refuse_holdout(cnf)
    os.makedirs(out, exist_ok=True)
    if os.listdir(out):
        raise SystemExit(f"{out} is not empty: every run needs a folder of its own, so that no check reads an older run's files")
    cores = parse_cores(opts.cores)
    pairs = [(cores[i], cores[i + 1]) for i in range(0, len(cores) - 1, 2)]
    if not pairs:
        raise SystemExit("two cores are needed: a formula's two runs are started together")
    jobs = max(1, min(opts.jobs, len(pairs), len(cnfs)))
    free = list(pairs[:jobs])
    lock = threading.Lock()

    def task(item):
        cnf, name = item
        with lock:
            pair = free.pop()
        try:
            return run_cell(pair, solver, tool, cnf, name, out, opts)
        finally:
            with lock:
                free.append(pair)

    with ThreadPoolExecutor(jobs) as pool:
        rows = list(pool.map(task, list(zip(cnfs, file_names(cnfs)))))
    problems = [f"{r['files']}: {p}" for r in rows for p in r.pop("_problems")]
    with open(os.path.join(out, "table.tsv"), "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    return rows, problems


def show(rows: list, proof: bool) -> None:
    def num(text):
        return f"{int(text):,}" if text and text.isdigit() else (text or "-")

    head = (f"{'formula':26} {'verdict':13} {'pass':13} {'tool':13} {'run':13} {'groups':>7} {'picked':>6} {'sizes':>7} "
            f"{'pass work':>13} {'watched':>13} {'tool work':>13}")
    if proof:
        head += f" {'lines':>7} {'gate':>15} {'proof=tool':>10}"
    print(head)
    for r in rows:
        ps = r["pass_status"] + (f"/{r['pass_where']}" if r["pass_where"] else "")
        ts = r["tool_status"] + (f"/{r['tool_where']}" if r["tool_where"] else "")
        line = (f"{r['cell'][:26]:26} {r['verdict']:13} {ps[:13]:13} {ts[:13]:13} {r['run'][:13]:13} {num(r['groups']):>7} "
                f"{num(r['picked']):>6} {r['picked_sizes'] or '-':>7} {num(r['pass_work']):>13} {num(r['watched']):>13} {num(r['tool_work']):>13}")
        if proof:
            line += f" {num(r['proof_lines']):>7} {r['gate'] or '-':>15} {r['proof_same'] or '-':>10}"
        print(line)


def cmd_run(args) -> int:
    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, stop_all)
    rows, problems = run_cells(args.solver, args.tool, args.cnf, args.out, args)
    show(rows, args.proof)
    for p in problems:
        print("PROBLEM:", p)
    verdicts = {}
    for r in rows:
        verdicts[r["verdict"]] = verdicts.get(r["verdict"], 0) + 1
    print(f"[pair-pass] {len(rows)} formulas: " + ", ".join(f"{n} {v}" for v, n in sorted(verdicts.items()))
          + f"; {len(problems)} problems; table in {os.path.join(args.out, 'table.tsv')}")
    return 1 if problems else 0


def options(**changes) -> argparse.Namespace:
    """The options of a run as the self-test wants them."""
    o = argparse.Namespace(proof=False, defaults=False, ticks=None, conflicts=0, jobs=1, cores="0-1", timeout=300.0,
                           gate_timeout=300.0, mem_mb=16000)
    for k, v in changes.items():
        setattr(o, k, v)
    return o


def cmd_selftest(args) -> int:
    """The matching toys through the pass and the tool with proofs: every
    count the same, the proofs through the gate and equal to the tool's.
    Then the checks themselves, each on a stand-in for the solver or the
    tool (a small shell script): a count that differs, a status that
    differs, a pass cut early, a run that fails, an answer with the wrong
    exit code, an UNKNOWN with no limit, a refutation the run does not
    answer, a wrong model, a memory-out, a run that never ends, the memory
    limit, the two runs started together, two inputs of one name, a file of
    the held-out suite, and the tool itself stopped by a signal."""
    sys.path.insert(0, str(ROOT / "tools"))
    import pair_parity  # noqa: E402  (the toy generator)

    failures = []
    with tempfile.TemporaryDirectory() as d:
        # 1. the real solver and the real tool on the toys
        cnfs, want = [], {}
        for kind in ("direct", "counter"):
            for n, status in ((3, "root-conflict"), (4, "none"), (5, "refuted"), (6, "none"), (7, "refuted"), (9, "refuted")):
                path = os.path.join(d, f"{kind}{n}.cnf")
                pair_parity.write_cnf(path, *pair_parity.toy(kind, n))
                cnfs.append(path)
                want[f"{kind}{n}"] = status
                if n in (5, 7):
                    # a renamed copy
                    nv, cls = pair_parity.toy(kind, n)
                    path = os.path.join(d, f"{kind}{n}s.cnf")
                    pair_parity.write_cnf(path, *pair_parity.shuffled(nv, cls, n))
                    cnfs.append(path)
                    want[f"{kind}{n}s"] = status
        rows, problems = run_cells(args.solver, args.tool, cnfs, os.path.join(d, "out"), options(proof=True, jobs=2, cores=args.cores))
        show(rows, True)
        if problems:
            failures.append(f"problems on the toys: {problems}")
        for r in rows:
            status = want[r["cell"]]
            ok = r["verdict"] == "same" and r["pass_status"] == status and r["tool_status"] == status
            if status == "refuted":
                ok = ok and r["run"] == "UNSATISFIABLE" and r["gate"] == "ok" and r["proof_same"] == "yes"
            if not ok:
                failures.append(f"{r['cell']}: wanted {status} and the same counts, got {r}")
        # the pass cut by its work limit: no problem, and said so
        rows, problems = run_cells(args.solver, args.tool, [os.path.join(d, "counter7.cnf")], os.path.join(d, "cut"), options(ticks=1, cores=args.cores))
        if problems or rows[0]["verdict"] != "pass-early" or rows[0]["pass_status"] != "limit":
            failures.append(f"a pass cut by its limit: {rows[0]['verdict']}, {rows[0]['pass_status']}, {problems}")
        # the pass cut in its second round of setting literals: it shows one
        # round, the tool, which runs on, two; no problem (one literal that
        # fails, and 500 clauses of two literals to make a round cost work)
        rounds = os.path.join(d, "rounds.cnf")
        with open(rounds, "w") as f:
            f.write("p cnf 1002 502\n-1 2 0\n-1 -2 0\n" + "".join(f"{2 * i + 1} {2 * i + 2} 0\n" for i in range(1, 501)))
        rows, problems = run_cells(args.solver, args.tool, [rounds], os.path.join(d, "rounds"), options(ticks=2, cores=args.cores))
        r = rows[0]
        if problems or r["verdict"] != "pass-early" or r["pass_status"] != "limit" or r["pass_where"] != "probing" or r["rounds"] != "1":
            failures.append(f"a pass cut in its second round: {r['verdict']}, {r['pass_status']} {r['pass_where']}, rounds {r['rounds']}, {problems}")
        # the tool cut while it was setting literals, by its cap of stored
        # entries (reported as where=exclusions, with no `failed`): its round
        # count is how far it came, and no difference. With `failed` in both
        # lines the step was over in both, and then the rounds must agree.
        whole = dict(status="none", vars="5", clauses="4", root_units="0", rounds="2", failed="1", exclusions="3", demands="0",
                     groups="0", largest_group="0", watched="9")
        cut = dict(status="limit", where="exclusions", vars="5", clauses="4", root_units="0", rounds="1", work="9")
        if compare(whole, cut, 5) != ("tool-early", []):
            failures.append(f"the tool cut inside its first step: {compare(whole, cut, 5)}")
        if compare(whole, dict(cut, failed="1"), 5) != ("tool-early", ["rounds"]):
            failures.append(f"a round count that differs after the step: {compare(whole, dict(cut, failed='1'), 5)}")
        if compare(dict(cut, watched="9"), dict(whole, work="9"), 5) != ("pass-early", []):
            failures.append(f"the pass cut inside its first step: {compare(dict(cut, watched='9'), dict(whole, work='9'), 5)}")
        # the tool out of time in its first propagation: its count of root
        # units is how far that came (no `rounds` in its line), no difference;
        # once a round is in both lines the root units must agree
        slow = dict(status="limit", where="probing", vars="5", clauses="4", root_units="1", work="9")
        if compare(dict(whole, root_units="3"), slow, 5) != ("tool-early", []):
            failures.append(f"the tool cut in its first propagation: {compare(dict(whole, root_units='3'), slow, 5)}")
        if compare(dict(whole, root_units="3"), dict(slow, rounds="2"), 5) != ("tool-early", ["root_units"]):
            failures.append(f"root units that differ after the first propagation: {compare(dict(whole, root_units='3'), dict(slow, rounds='2'), 5)}")
        # with the shipped defaults around the pass: the same counts
        rows, problems = run_cells(args.solver, args.tool, [os.path.join(d, "counter7.cnf"), os.path.join(d, "direct6.cnf")], os.path.join(d, "shipped"),
                                   options(defaults=True, proof=True, cores=args.cores))
        if problems or [r["verdict"] for r in rows] != ["same", "same"]:
            failures.append(f"with the shipped defaults: {[r['verdict'] for r in rows]}, {problems}")
        table = list(csv.DictReader(open(os.path.join(d, "out", "table.tsv")), delimiter="\t"))
        if len(table) != len(cnfs) or table[0]["cell"] != "direct3" or table[0]["input"] != cnfs[0] or "\r" in open(os.path.join(d, "out", "table.tsv")).read():
            failures.append("table.tsv does not hold the rows")

        # 2. the checks, on stand-ins
        def stand_in(name: str, body: str) -> str:
            path = os.path.join(d, name)
            with open(path, "w") as f:
                f.write("#!/bin/bash\n" + body + "\n")
            os.chmod(path, 0o755)
            return path

        tiny = os.path.join(d, "tiny.cnf")
        open(tiny, "w").write("p cnf 1 1\n1 0\n")
        counts = "vars=1 clauses=1 root_units=1 rounds=1 failed=0 exclusions=0 demands=0 groups=0 largest_group=0"
        pass_line = f"c structpair status=none {counts} watched=7 work=3"
        tool_line = f"c pairparity status=none {counts} seconds=0.0 work=7 read_seconds=0.0 peak_mb=2"
        unknown = "echo 's UNKNOWN'; exit 0"
        good_tool = stand_in("tool-good", f"echo '{tool_line}'")

        def check(name: str, solver_body: str, want: str, tool=None, timeout: float = 30, inputs=None, verdict=None, **changes) -> list:
            rows, problems = run_cells(stand_in(name, solver_body), tool or good_tool, inputs or [tiny], os.path.join(d, name + ".out"),
                                       options(timeout=timeout, gate_timeout=30, cores=args.cores, **changes))
            if want == "problem" and not problems:
                failures.append(f"{name}: no problem reported ({[(r['verdict'], r['run']) for r in rows]})")
            if want == "none" and problems:
                failures.append(f"{name}: a problem reported where there is none: {problems}")
            if verdict and [r["verdict"] for r in rows] != [verdict] * len(rows):
                failures.append(f"{name}: verdict {[r['verdict'] for r in rows]}, wanted {verdict}")
            return rows

        def running(pidfile: str) -> list:
            left = []
            for pid in open(pidfile).read().split():
                try:
                    os.kill(int(pid), 0)
                    left.append(pid)
                except ProcessLookupError:
                    pass
            return left

        # the same counts, a search stopped at its conflict limit: no problem
        check("same", f"echo '{pass_line}'; {unknown}", "none", verdict="same")
        # one count differs; the watched clauses differ; the status differs
        check("count", f"echo '{pass_line}' | sed 's/failed=0/failed=1/'; {unknown}", "problem", verdict="DIFFERENT")
        check("watched", f"echo '{pass_line}' | sed 's/watched=7/watched=8/'; {unknown}", "problem", verdict="DIFFERENT")
        check("status", f"echo '{pass_line}' | sed 's/status=none/status=root-conflict/'; {unknown}", "problem", verdict="DIFFERENT")
        # a field one line has and the other lacks
        check("missing", f"echo '{pass_line}' | sed 's/ groups=0//'; {unknown}", "problem", verdict="DIFFERENT")
        # the pass's own work is its own: it may be anything
        check("work", f"echo '{pass_line}' | sed 's/work=3/work=999/'; {unknown}", "none", verdict="same")
        # a pass cut early: the counts it reached are compared, the rest is not
        early = "c structpair status=limit where=groups vars=1 clauses=1 root_units=1 rounds=1 failed=0 exclusions=0 watched=2 work=1"
        check("early", f"echo '{early}'; {unknown}", "none", verdict="pass-early")
        check("earlybad", f"echo '{early}' | sed 's/exclusions=0/exclusions=5/'; {unknown}", "problem", verdict="pass-early")
        # the tool at a limit of its own
        check("toolearly", f"echo '{pass_line}'; {unknown}", "none", verdict="tool-early",
              tool=stand_in("tool-early", "echo 'c pairparity status=limit where=groups vars=1 clauses=1 root_units=1 rounds=1 failed=0 exclusions=0 seconds=1.0 work=5 read_seconds=0.0 peak_mb=2'"))
        # a header that declares more variables than the formula uses: the
        # tool counts the declared ones, the pass the used ones
        roomy = os.path.join(d, "roomy.cnf")
        open(roomy, "w").write("p cnf 5 1\n1 0\n")
        check("declared", f"echo '{pass_line}'; {unknown}", "none", verdict="same", inputs=[roomy],
              tool=stand_in("tool-declared", f"echo '{tool_line}' | sed 's/vars=1/vars=5/'"))
        check("vars", f"echo '{pass_line}' | sed 's/vars=1/vars=2/'; {unknown}", "problem")
        # no line of the pass; a tool that fails
        check("noline", unknown, "problem", verdict="no-comparison")
        check("toolfails", f"echo '{pass_line}'; {unknown}", "problem", tool=stand_in("tool-fails", "exit 2"))
        # a solver that fails at once is an error, not a timeout
        rows = check("fails", "exit 1", "problem")
        if not rows[0]["run"].startswith("ERROR"):
            failures.append(f"a failing solver is read as {rows[0]['run']}")
        # an answer with the wrong exit code
        check("wrongcode", f"echo '{pass_line}'; echo 's UNSATISFIABLE'; exit 0", "problem")
        # an UNKNOWN is fine under the conflict limit and an error without one
        check("nobudget", f"echo '{pass_line}'; {unknown}", "problem", conflicts=-1)
        # a model that satisfies the input, one that does not, none at all
        rows = check("model", f"echo '{pass_line}'; echo 's SATISFIABLE'; echo 'v 1 0'; exit 10", "none")
        if rows[0]["model"] != "ok":
            failures.append(f"a right model is read as {rows[0]['model']}")
        rows = check("badmodel", f"echo '{pass_line}'; echo 's SATISFIABLE'; echo 'v -1 0'; exit 10", "problem")
        if rows[0]["model"] != "FAIL":
            failures.append(f"a wrong model is read as {rows[0]['model']}")
        check("nomodel", f"echo '{pass_line}'; echo 's SATISFIABLE'; exit 10", "problem")
        # the pass says refuted and the run does not answer UNSATISFIABLE
        refuted = pass_line.replace("status=none", "status=refuted")
        check("unanswered", f"echo '{refuted}'; {unknown}", "problem")
        # the pass's own check failed, or its proof could not be written
        check("checkfailed", f"echo 'c structpair status=check-failed where=sum vars=1 clauses=1 work=1'; {unknown}", "problem")
        check("prooffailed", f"echo 'c structpair status=proof-failed where=proof vars=1 clauses=1 work=1'; {unknown}", "problem")
        # a memory-out: the allocator's message, or the solver's own line
        rows = check("memout", "echo 'memory allocation of 99 bytes failed' >&2; kill -ABRT $$", "problem")
        if rows[0]["run"] != "MEMOUT":
            failures.append(f"a memory-out is read as {rows[0]['run']}")
        # the memory limit is set (16,000 MB in KB), the options are passed,
        # and no work limit of the environment's is passed on
        os.environ["SAT_LIMIT_TICKS"] = "1"
        try:
            body = ("test \"$(ulimit -v)\" = 16384000 || exit 3; test -z \"$SAT_LIMIT_TICKS\" || exit 5; "
                    "case \"$*\" in *--structpair=1*--structpairticks=7*--conflicts=0*) ;; *) exit 6;; esac; "
                    "case \"$*\" in *--gauss=0*) ;; *) exit 7;; esac; " + f"echo '{pass_line}'; {unknown}")
            rows = check("limit", body, "none", ticks=7)
            body = "case \"$*\" in *--gauss=0*) exit 8;; esac; " + f"echo '{pass_line}'; {unknown}"
            rows += check("asshipped", body, "none", defaults=True)
        finally:
            del os.environ["SAT_LIMIT_TICKS"]
        if any(r["run"] != "UNKNOWN" for r in rows):
            failures.append(f"the memory limit is not set, an option is not passed, or a work limit is passed on: {[r['run'] for r in rows]}")
        # a run that never ends is a TIMEOUT, no problem, and nothing of its
        # group is left running: its child wrote its own pid, and is gone
        pidfile = os.path.join(d, "child.pid")
        hang = f"(echo $BASHPID >> {shlex.quote(pidfile)}; exec sleep 600) & wait"
        start = time.time()
        rows = check("hangs", hang, "none", timeout=1, tool=stand_in("tool-hangs", hang))
        if rows[0]["run"] != "TIMEOUT" or rows[0]["tool_status"] != "TIMEOUT":
            failures.append(f"runs past the limit are read as {rows[0]['run']} and {rows[0]['tool_status']}")
        if time.time() - start > 180:
            failures.append("stopping runs at the limit took over three minutes")
        if running(pidfile) or len(open(pidfile).read().split()) != 2:
            failures.append(f"children left running after the limit: {running(pidfile)} (pids written: {open(pidfile).read().split()})")
        # the two runs of a formula are started together: each stand-in waits
        # for the other's start mark
        mark = os.path.join(d, "mark")
        wait = f"touch {shlex.quote(mark)}.$$; for i in $(seq 200); do [ $(ls {shlex.quote(mark)}.* | wc -l) -ge 2 ] && break; sleep 0.05; done; [ $(ls {shlex.quote(mark)}.* | wc -l) -ge 2 ] || exit 4; "
        check("together", wait + f"echo '{pass_line}'; {unknown}", "none", verdict="same", tool=stand_in("tool-together", wait + f"echo '{tool_line}'"))
        # two inputs of one name (in two folders) keep their own files
        twins = []
        for folder in ("a", "b"):
            os.makedirs(os.path.join(d, folder))
            twins.append(os.path.join(d, folder, "0123456789abcdef0123456789abcdef-twin.cnf"))
            open(twins[-1], "w").write("p cnf 1 1\n1 0\n")
        rows = check("twins", f"for a in \"$@\"; do last=$a; done; echo \"c input $last\"; echo '{pass_line}'; {unknown}", "none", inputs=twins)
        if len({r["files"] for r in rows}) != 2 or [r["input"] for r in rows] != twins:
            failures.append(f"two inputs of one name: files {[r['files'] for r in rows]}")
        for r in rows:
            text = open(os.path.join(d, "twins.out", f"{r['files']}.pass.out")).read()
            if f"c input {r['input']}\n" not in text:
                failures.append(f"two inputs of one name: {r['files']}.pass.out is not the run of {r['input']}")
        # a folder an older run wrote to is refused
        try:
            run_cells(stand_in("same", f"echo '{pass_line}'; {unknown}"), good_tool, [tiny], os.path.join(d, "same.out"), options(cores=args.cores))
            failures.append("a second run into the same folder is not refused")
        except SystemExit:
            pass
        # a file of the held-out suite is refused before anything runs
        held = os.path.join(d, "sat-comp-2026")
        os.makedirs(held)
        open(os.path.join(held, "x.cnf"), "w").write("p cnf 1 1\n1 0\n")
        link = os.path.join(d, "innocent.cnf")
        os.symlink(os.path.join(held, "x.cnf"), link)
        for path in (os.path.join(held, "x.cnf"), link):
            try:
                run_cells(stand_in("same", f"echo '{pass_line}'; {unknown}"), good_tool, [path], os.path.join(d, "held.out"), options(cores=args.cores))
                failures.append(f"{path}: a file of the held-out suite is read")
            except SystemExit:
                pass
        if os.path.exists(os.path.join(d, "held.out")):
            failures.append("a run on the held-out suite made its folder")
        # the tool stopped by a signal stops what it started
        pidfile2 = os.path.join(d, "child2.pid")
        hang2 = stand_in("hangs2", f"(echo $BASHPID >> {shlex.quote(pidfile2)}; exec sleep 600) & wait")
        runner = subprocess.Popen([sys.executable, os.path.abspath(__file__), "run", "--solver", hang2, "--tool", hang2, "--out", os.path.join(d, "signal.out"),
                                   "--cores", args.cores, "--timeout", "600", tiny], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        end = time.time() + 30
        while time.time() < end and not (os.path.exists(pidfile2) and len(open(pidfile2).read().split()) == 2):
            time.sleep(0.05)
        runner.send_signal(signal.SIGTERM)
        try:
            code = runner.wait(timeout=60)
        except subprocess.TimeoutExpired:
            runner.kill()
            code = None
        if code != 128 + signal.SIGTERM:
            failures.append(f"the tool stopped by SIGTERM exits with {code}")
        if not os.path.exists(pidfile2) or len(open(pidfile2).read().split()) != 2 or running(pidfile2):
            failures.append(f"the tool stopped by SIGTERM leaves its runs: {running(pidfile2) if os.path.exists(pidfile2) else 'none started'}")
            for pid in running(pidfile2) if os.path.exists(pidfile2) else []:
                os.kill(int(pid), signal.SIGKILL)
    for f in failures:
        print("FAIL:", f)
    print("[pair-pass] selftest", "FAILED" if failures else "ok")
    return 1 if failures else 0


def main(argv) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("cnf", nargs="+")
    r.add_argument("--solver", required=True)
    r.add_argument("--tool", default=str(DEFAULT_TOOL), help="tools/pair-parity's binary (cargo build --release there)")
    r.add_argument("--out", required=True)
    r.add_argument("--proof", action="store_true", help="write proofs, check them with tools/proof_gate.py, compare them with the tool's")
    r.add_argument("--defaults", action="store_true", help="the shipped defaults plus the pass (default: the pass alone in the stage)")
    r.add_argument("--ticks", type=int, default=None, help="the pass's work limit, --structpairticks (thousands of ticks)")
    r.add_argument("--conflicts", type=int, default=0, help="the search's conflict limit (-1: none)")
    r.add_argument("--jobs", type=int, default=1, help="formulas at a time (two cores each)")
    r.add_argument("--cores", default="16,17,34,35", help="the cores to pin runs to, two neighbours per formula")
    r.add_argument("--timeout", type=float, default=3600)
    r.add_argument("--gate-timeout", type=float, default=7200)
    r.add_argument("--mem-mb", type=int, default=16000, help="memory limit per process")
    r.set_defaults(func=cmd_run)
    s = sub.add_parser("selftest")
    s.add_argument("--solver", required=True)
    s.add_argument("--tool", default=str(DEFAULT_TOOL))
    s.add_argument("--cores", default="16,17,34,35")
    s.set_defaults(func=cmd_selftest)
    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
