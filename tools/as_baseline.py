#!/usr/bin/env python3
"""Baselines for the assumptions branch (epic SAT-playground-bp3).

The rule of the branch is "off means off": with no assumptions the solver must
do exactly what main's solver does, step for step. This tool makes that
checkable. It runs one solver binary over a fixed set of cells under a work
limit, so every run ends at the same point however busy the host is, and
writes one row per cell. `compare` then checks two such tables field by field.

Sets:
  stock     the stock path (structure passes and engines off, the options
            tools/parity.py uses against the C kissat) on tests/cnf
  stockmed  the stock path on the 100 medium cells
  default   the shipped defaults on the 100 medium cells
  split     the one-stage control split (--ctlsplit=1 --ctlsplitassume=0)
            on the 100 medium cells and the four oisc cells of 2025, where
            the split fires: the one-stage split must stay what it is
  defaultsplit
            the shipped defaults, no option, on the 103 cells of set split.
            Since 2026-11-18 the defaults split in two stages, so this set
            covers the cells where the default path fires the split
  full      the shipped defaults on all 400 cells of 2025, each cell under
            its own work budget (benchmarks/rl/cells_2025.tsv, column
            B_cell). The proof goes through a pipe and is hashed as it
            comes, so no proof file is kept on disk (--proof pipe; the hash
            is the one a file would give)

Each run is the binary as run.sh calls it, with a proof path, plus -s and
--seed=0. Per cell the table has: the exit code, the answer, the work-clock
line, a hash of the -s counters, a hash of the whole output with times and
paths taken out, a hash of the model, and the size and sha256 of each proof
file (the DRAT file, the .pbp file and the .derived.cnf file). Peak memory and
wall time are recorded too, but they are not exact and `compare` only reports
them.

usage:
  as_baseline.py run --solver BIN --set default --out DIR [--limit-ticks N] [--proof pipe]
  as_baseline.py compare DIR_A DIR_B
  as_baseline.py renormalize DIR
  as_baseline.py selftest
"""

import argparse
import difflib
import fcntl
import hashlib
import json
import lzma
import os
import queue
import re
import resource
import shutil
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PARITY = os.path.join(ROOT, "solver", "13-kissat-rs", "tools", "parity.py")

# 32 jobs on physical cores, the layout of the 32-job harness (CLAUDE.md,
# "Benchmarking operations"): cores 16, 17, 34 and 35 stay free.
DEFAULT_CORES = list(range(0, 16)) + list(range(18, 34))
MEM_BYTES = 16 * 1024 ** 3

# Work limits per set (the work clock W, CLAUDE.md "Evaluation"). PER_CELL:
# each cell has its own, read from CELLS_TABLE.
PER_CELL = -1
DEFAULT_LIMIT = {"stock": 0, "stockmed": 2_000_000_000, "default": 10_000_000_000,
                 "split": 10_000_000_000, "defaultsplit": 10_000_000_000, "full": PER_CELL}
CELLS_TABLE = os.path.join(ROOT, "benchmarks", "rl", "cells_2025.tsv")
OISC = ["113e692e379518bc3277855277dcc1b8-oisc-subrv-sll-nested-8",
        "d5b11b0b73eb4ecebdbf6ee8143da689-oisc-subrv-and-nested-11",
        "5aed29ce52192a55ffbd2a6f340017e7-oisc-subrv-and-nested-12",
        "053e06424279f5cfec8bb14dfa9af23c-oisc-subrv-and-nested-15"]

EXACT_FIELDS = ["exit", "status", "workclock", "counters_sha", "text_sha", "model_sha",
                "proof_bytes", "proof_sha", "pbp_bytes", "pbp_sha", "derived_bytes", "derived_sha"]
FIELDS = ["cell"] + EXACT_FIELDS + ["ncounters", "maxrss_kb", "wall_s"]

SECTION_RE = re.compile(r"^c ---- \[ (.+?) \] -+$")
STAT_RE = re.compile(r"^c ([a-z_0-9]+):\s+(\d+)")
ROW_TIME_RE = re.compile(r"^\d+\.\d\d$")
# a wall time on an exit line (the free-choice walk prints walk_ms, build_ms and table_us, the
# twin-block step and the input enumeration a plain ms)
MS_RE = re.compile(r"^((?:[a-z_]+_)?[mu]s)=\d+$")


def stock_options():
    """The stock path's options, read from parity.py so there is one list."""
    text = open(PARITY).read()
    m = re.search(r"sextra = extra if args\.structure else \[(.*?)\] \+ extra", text, re.S)
    if not m:
        raise SystemExit(f"cannot find the stock option list in {PARITY}")
    opts = re.findall(r'"(--[a-z0-9]+=\d+)"', m.group(1))
    if len(opts) < 5:
        raise SystemExit(f"stock option list in {PARITY} looks wrong: {opts}")
    return opts


def cell_budgets():
    """Cell name -> its work budget (column B_cell of CELLS_TABLE)."""
    with open(CELLS_TABLE) as f:
        lines = [line.rstrip("\r\n") for line in f if not line.startswith("#")]
    head = lines[0].split("\t")
    stem, budget = head.index("stem"), head.index("B_cell")
    out = {}
    for line in lines[1:]:
        vals = line.split("\t")
        out[vals[stem]] = int(vals[budget])
    return out


def cells_of(set_name):
    """(cell name, path) pairs of a set, sorted by name."""
    out = []
    if set_name == "full":
        d = os.path.join(ROOT, "benchmarks", "sat-comp-2025")
        for f in sorted(os.listdir(d)):
            if f.endswith(".cnf.xz"):
                out.append((f[:-len(".cnf.xz")], os.path.join(d, f)))
        if len(out) != 400:
            raise SystemExit(
                f"{d} has {len(out)} cells, expected 400 (in a worktree, run tools/worktree_links.sh first)")
    elif set_name == "stock":
        for sub in ("tests/cnf/sat", "tests/cnf/unsat"):
            d = os.path.join(ROOT, sub)
            for f in sorted(os.listdir(d)):
                if f.endswith(".cnf"):
                    out.append((sub.split("/")[-1] + "/" + f[:-4], os.path.join(d, f)))
    else:
        d = os.path.join(ROOT, "benchmarks", "sat-comp-2025-medium")
        for f in sorted(os.listdir(d)):
            if f.endswith(".cnf.xz"):
                out.append((f[:-len(".cnf.xz")], os.path.join(d, f)))
        if len(out) != 100:
            raise SystemExit(
                f"{d} has {len(out)} cells, expected 100 (in a worktree, run tools/worktree_links.sh first)")
        if set_name in ("split", "defaultsplit"):
            full = os.path.join(ROOT, "benchmarks", "sat-comp-2025")
            have = {cell for cell, _ in out}
            for stem in OISC:
                path = os.path.join(full, stem + ".cnf.xz")
                if not os.path.exists(path):
                    raise SystemExit(f"missing {path}")
                if stem not in have:    # one of them is a medium cell already
                    out.append((stem, path))
            out.sort()
    return out


def counters_of(lines):
    """First-column counters of the -s statistics block, as parity.py reads them."""
    stats = {}
    in_stats = False
    for line in lines:
        m = SECTION_RE.match(line)
        if m:
            in_stats = m.group(1) == "statistics"
            continue
        if in_stats:
            s = STAT_RE.match(line)
            if s:
                stats[s.group(1)] = int(s.group(2))
    return stats


def normalize(lines, paths):
    """The output with times, memory and paths taken out.

    What stays is everything the search decides: the report rows (without
    their seconds and MB columns), the answer, the counters, the glue table
    and the exit lines.
    """
    out = []
    section = ""
    for line in lines:
        m = SECTION_RE.match(line)
        if m:
            section = m.group(1)
            out.append(f"[{section}]")
            continue
        if section in ("banner", "proving", "profiling"):
            continue
        if line.startswith("v "):
            continue  # the model has its own hash
        for i, p in enumerate(paths):
            if p and p in line:
                line = line.replace(p, f"<path{i}>")
        if " seconds" in line:
            continue
        if line.startswith("c maximum-resident-set-size:") or line.startswith("c process-time:") \
                or line.startswith("c real-time:"):
            continue
        if section == "statistics":
            s = STAT_RE.match(line)
            if s:
                out.append(f"{s.group(1)}={s.group(2)}")
            continue
        tok = line.split()
        if section == "solving":
            if len(tok) >= 6 and tok[0] == "c" and ROW_TIME_RE.match(tok[2]):
                out.append(" ".join(tok[:2] + tok[4:]))  # drop seconds and MB
                continue
        # One space between words: the report's header lines are laid out
        # by the width of the seconds and MB columns.  And no milliseconds.
        # Both found by running the same build twice: 19 of 200 cells
        # differed in nothing but the spacing, 3 more in a walk_ms field.
        out.append(" ".join(MS_RE.sub(r"\1=<t>", t) for t in tok))
    return out


def sha_text(lines):
    h = hashlib.sha256()
    for line in lines:
        h.update(line.encode())
        h.update(b"\n")
    return h.hexdigest()


def sha_file(path):
    """(size, sha256) of a file, or (-1, 'none') when it does not exist."""
    if not os.path.isfile(path):
        return -1, "none"
    h = hashlib.sha256()
    n = 0
    with open(path, "rb") as f:
        while True:
            block = f.read(1 << 22)
            if not block:
                break
            h.update(block)
            n += len(block)
    return n, h.hexdigest()


class PipeHash(threading.Thread):
    """Reads a named pipe to its end and keeps the size and the sha256 of what
    came through: the proof of a long run, without the file. `finish` gives
    what `sha_file` gives for a file: (-1, 'none') if nothing ever opened the
    pipe for writing."""

    def __init__(self, path):
        super().__init__(daemon=True)
        self.path = path
        self.size = 0
        self.sha = hashlib.sha256()
        self.opened = False
        os.mkfifo(path)
        self.start()

    def run(self):
        with open(self.path, "rb") as f:    # returns once a writer has the pipe open
            self.opened = True
            try:
                fcntl.fcntl(f.fileno(), 1031, 1 << 20)    # F_SETPIPE_SZ: fewer wake-ups
            except OSError:
                pass
            while True:
                block = f.read(1 << 20)
                if not block:
                    break
                self.sha.update(block)
                self.size += len(block)

    def finish(self):
        """Call when the writer is gone."""
        self.join(timeout=0.5)
        forced = False
        if self.is_alive() and not self.opened:
            # the writer never opened the pipe: open and close it, so the reader ends
            try:
                os.close(os.open(self.path, os.O_WRONLY | os.O_NONBLOCK))
                forced = True
            except OSError:
                pass
        self.join()
        return (-1, "none") if forced else (self.size, self.sha.hexdigest())


def peak_kb(pid, solver):
    """The process's own peak memory in kB, or 0 when it cannot be read.

    Not `ru_maxrss`: a child keeps its parent's size at the fork as its
    maximum, so every small run showed this tool's own few hundred MB. VmHWM
    belongs to the memory image, which is new after the exec; it is read only
    once the process runs the solver."""
    try:
        if os.readlink(f"/proc/{pid}/exe") != solver:
            return 0
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return 0


# Set by an interrupt (Ctrl-C, SIGTERM): every running solver is killed at its
# next poll (20 ms) and no further cell starts.
CANCEL = threading.Event()


class Cancelled(Exception):
    pass


def run_cell(solver, opts, limit, cell, path, out_dir, core, wall_limit, pipe=False):
    if CANCEL.is_set():
        raise Cancelled()
    safe = cell.replace("/", "__")
    work = os.path.join(out_dir, "_work", safe)
    os.makedirs(work, exist_ok=True)
    if path.endswith(".xz"):
        cnf = os.path.join(work, "in.cnf")
        with lzma.open(path, "rb") as src, open(cnf, "wb") as dst:
            shutil.copyfileobj(src, dst, 1 << 22)
    else:
        cnf = path
    proof = os.path.join(work, "proof.out")
    raw = os.path.join(out_dir, "raw", safe + ".out")
    err = os.path.join(out_dir, "raw", safe + ".err")
    cmd = [solver, "-s", "--seed=0"] + opts + [cnf, proof]
    env = dict(os.environ)
    env.pop("SAT_LIMIT_TICKS", None)
    if limit:
        env["SAT_LIMIT_TICKS"] = str(limit)

    def pre():
        os.sched_setaffinity(0, {core})
        resource.setrlimit(resource.RLIMIT_AS, (MEM_BYTES, MEM_BYTES))

    hasher = PipeHash(proof) if pipe else None
    start = time.time()
    with open(raw, "wb") as fo, open(err, "wb") as fe:
        p = subprocess.Popen(cmd, stdout=fo, stderr=fe, env=env, preexec_fn=pre)
        killed = False
        peak = 0
        real = os.path.realpath(solver)
        while True:
            peak = max(peak, peak_kb(p.pid, real))
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.time() - start > wall_limit or CANCEL.is_set():
                p.kill()
                killed = True
                pid, status, usage = os.wait4(p.pid, 0)
                break
            time.sleep(0.02)
        p.returncode = os.waitstatus_to_exitcode(status)
    proved = hasher.finish() if hasher else None
    if CANCEL.is_set():
        shutil.rmtree(work, ignore_errors=True)
        raise Cancelled()
    wall = time.time() - start

    lines = open(raw, errors="replace").read().splitlines()
    status_line = "none"
    workclock = "none"
    model = []
    for line in lines:
        if line.startswith("s "):
            status_line = line[2:].strip()
        elif line.startswith("c workclock "):
            workclock = line[len("c workclock "):].strip()
        elif line.startswith("v "):
            model.append(line)
    counters = counters_of(lines)
    norm = normalize(lines, [proof, cnf])
    with open(os.path.join(out_dir, "out", safe + ".txt"), "w") as f:
        f.write("\n".join(norm) + "\n")
    pb, ps = proved if proved else sha_file(proof)
    qb, qs = sha_file(proof + ".pbp")
    db, ds = sha_file(proof + ".derived.cnf")
    shutil.rmtree(work, ignore_errors=True)
    return {
        "cell": cell,
        "exit": "WALL-LIMIT" if killed else str(p.returncode),
        "status": status_line,
        "workclock": workclock,
        "counters_sha": sha_text(f"{k}={v}" for k, v in sorted(counters.items())),
        "text_sha": sha_text(norm),
        "model_sha": sha_text(model) if model else "none",
        "proof_bytes": str(pb), "proof_sha": ps,
        "pbp_bytes": str(qb), "pbp_sha": qs,
        "derived_bytes": str(db), "derived_sha": ds,
        "ncounters": str(len(counters)),
        "maxrss_kb": str(peak),
        "wall_s": f"{wall:.1f}",
    }


def cmd_run(args):
    solver = os.path.abspath(args.solver)
    if not os.access(solver, os.X_OK):
        raise SystemExit(f"not an executable: {solver}")
    opts = stock_options() if args.set in ("stock", "stockmed") else []
    if args.set == "split":
        # the one-stage split; the two stages are the default since 2026-11-18
        opts = ["--ctlsplit=1", "--ctlsplitassume=0"]
    opts += args.options.split() if args.options else []
    limit = DEFAULT_LIMIT[args.set] if args.limit_ticks is None else args.limit_ticks
    cells = cells_of(args.set)
    budgets = cell_budgets() if limit == PER_CELL else {}
    missing = [cell for cell, _ in cells if limit == PER_CELL and cell not in budgets]
    if missing:
        raise SystemExit(f"{CELLS_TABLE} has no budget for {len(missing)} cells, e.g. {missing[0]}")
    pipe = (args.proof or ("pipe" if args.set == "full" else "file")) == "pipe"
    out_dir = os.path.abspath(args.out)
    if os.path.exists(os.path.join(out_dir, "results.tsv")):
        raise SystemExit(f"{out_dir} already holds a results.tsv; give a fresh folder")
    for sub in ("raw", "out", "_work"):
        os.makedirs(os.path.join(out_dir, sub), exist_ok=True)
    cores = [int(c) for c in args.cores.split(",")] if args.cores else DEFAULT_CORES
    cores = cores[:args.jobs]
    meta = {
        "set": args.set, "solver": solver, "solver_sha256": sha_file(solver)[1],
        "options": opts, "cells": len(cells), "cores": cores,
        "limit_ticks": f"per cell: column B_cell of {os.path.relpath(CELLS_TABLE, ROOT)}" if budgets else limit,
        "proof": "pipe" if pipe else "file",
        "mem_bytes": MEM_BYTES, "started": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "host": os.uname().nodename, "loadavg_start": os.getloadavg()[0],
    }
    print(f"[as_baseline] set={args.set} cells={len(cells)} limit={'per cell' if budgets else limit} "
          f"proof={'pipe' if pipe else 'file'} jobs={len(cores)} "
          f"solver={solver} sha256={meta['solver_sha256'][:16]}", flush=True)
    pool = queue.Queue()
    for c in cores:
        pool.put(c)

    def job(item):
        cell, path = item
        core = pool.get()
        try:
            return run_cell(solver, opts, budgets.get(cell, limit), cell, path, out_dir, core,
                            args.wall_limit, pipe)
        finally:
            pool.put(core)

    def on_term(_signum, _frame):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, on_term)
    rows = []
    t0 = time.time()
    ex = ThreadPoolExecutor(max_workers=len(cores))
    try:
        for row in ex.map(job, cells):
            rows.append(row)
            print(f"  {row['cell'][:44]:44s} {row['status']:14s} exit={row['exit']:3s} "
                  f"{row['wall_s']:>7s}s proof={row['proof_bytes']}", flush=True)
    except (KeyboardInterrupt, Cancelled):
        # the workers kill their solvers at the next poll and start no more
        CANCEL.set()
        ex.shutdown(wait=True, cancel_futures=True)
        shutil.rmtree(os.path.join(out_dir, "_work"), ignore_errors=True)
        print(f"[as_baseline] interrupted after {len(rows)} of {len(cells)} cells: no table written", flush=True)
        return 130
    ex.shutdown(wait=True)
    meta["finished"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    meta["elapsed_s"] = round(time.time() - t0, 1)
    rows.sort(key=lambda r: r["cell"])
    with open(os.path.join(out_dir, "results.tsv"), "w") as f:
        f.write("\t".join(FIELDS) + "\n")
        for row in rows:
            f.write("\t".join(row[k] for k in FIELDS) + "\n")
    with open(os.path.join(out_dir, "meta.json"), "w") as f:
        json.dump(meta, f, indent=1)
        f.write("\n")
    shutil.rmtree(os.path.join(out_dir, "_work"), ignore_errors=True)
    by = {}
    for row in rows:
        by[row["status"]] = by.get(row["status"], 0) + 1
    print(f"[as_baseline] done in {meta['elapsed_s']} s: {by}; table {out_dir}/results.tsv", flush=True)
    bad = [r["cell"] for r in rows if r["exit"] == "WALL-LIMIT" or r["workclock"] == "none"]
    if bad:
        print(f"[as_baseline] NOT COMPARABLE, {len(bad)} cells hit the wall limit or printed no "
              f"work-clock line (a run that dies on memory prints none): {bad}", flush=True)
        return 1
    return 0


def read_table(d):
    path = os.path.join(d, "results.tsv") if os.path.isdir(d) else d
    rows = {}
    with open(path) as f:
        head = f.readline().rstrip("\n").split("\t")
        for line in f:
            vals = line.rstrip("\n").split("\t")
            row = dict(zip(head, vals))
            rows[row["cell"]] = row
    return rows


def text_without(path, ignore):
    """The lines of a normalized output that do not match `ignore`."""
    return [line for line in open(path).read().splitlines() if not ignore.search(line)]


def cmd_compare(args):
    a, b = read_table(args.a), read_table(args.b)
    ignore = re.compile(args.ignore_lines) if args.ignore_lines else None
    skip = {f for f in getattr(args, "skip_fields", "").split(",") if f}
    unknown = skip - set(EXACT_FIELDS)
    if unknown:
        print(f"unknown fields in --skip-fields: {sorted(unknown)}")
        return 2
    fields = [k for k in EXACT_FIELDS if k not in skip]
    failures = 0
    text_only = 0    # cells whose text differs only in lines --ignore-lines names
    for cell in sorted(set(a) | set(b)):
        if cell not in a or cell not in b:
            print(f"DIFF {cell}: only in {'A' if cell in a else 'B'}")
            failures += 1
            continue
        ra, rb = a[cell], b[cell]
        diffs = [k for k in fields if ra[k] != rb[k]]
        if diffs == ["text_sha"] and ignore and os.path.isdir(args.a) and os.path.isdir(args.b):
            # two runs with different options print different option lines:
            # with --ignore-lines the rest of the text has to be the same
            safe = cell.replace("/", "__") + ".txt"
            pa, pb = os.path.join(args.a, "out", safe), os.path.join(args.b, "out", safe)
            if os.path.isfile(pa) and os.path.isfile(pb) and text_without(pa, ignore) == text_without(pb, ignore):
                text_only += 1
                continue
        if not diffs:
            continue
        failures += 1
        print(f"DIFF {cell}: {', '.join(diffs)}")
        for k in ("exit", "status", "workclock"):
            if k in diffs:
                print(f"    A {k}: {ra[k]}")
                print(f"    B {k}: {rb[k]}")
        if "text_sha" in diffs and os.path.isdir(args.a) and os.path.isdir(args.b):
            safe = cell.replace("/", "__") + ".txt"
            pa, pb = os.path.join(args.a, "out", safe), os.path.join(args.b, "out", safe)
            if os.path.isfile(pa) and os.path.isfile(pb):
                la, lb = open(pa).read().splitlines(), open(pb).read().splitlines()
                shown = 0
                for d in difflib.unified_diff(la, lb, "A", "B", lineterm="", n=0):
                    print("    " + d)
                    shown += 1
                    if shown >= args.max_diff:
                        print("    ...")
                        break
    both = [c for c in a if c in b]
    mem = []
    for c in both:
        x, y = int(a[c]["maxrss_kb"]), int(b[c]["maxrss_kb"])
        if x and y and abs(x - y) > 16 * 1024 and (y > 1.05 * x or x > 1.05 * y):
            mem.append((c, x, y))
    for c, x, y in mem:
        print(f"note {c}: peak memory A {x // 1024} MB, B {y // 1024} MB ({y / x:.3f}x)")
    lines = [c for c in both if a[c]["workclock"] != "none" or b[c]["workclock"] != "none"]
    equal = sum(a[c]["workclock"] == b[c]["workclock"] for c in lines)
    none_a = sorted(c for c in both if a[c]["workclock"] == "none")
    none_b = sorted(c for c in both if b[c]["workclock"] == "none")
    print(f"work-clock lines equal on {equal} of the {len(lines)} cells that print one; "
          f"no line: A {len(none_a)}, B {len(none_b)}"
          + ("" if none_a == none_b else " (NOT the same cells)")
          + (f": {[c[33:] for c in none_a]}" if none_a and none_a == none_b else ""))
    wa = sum(float(a[c]["wall_s"]) for c in both)
    wb = sum(float(b[c]["wall_s"]) for c in both)
    print(f"{len(both) - failures}/{len(both)} cells identical in every exact field "
          f"({', '.join(fields)})" + (f" (left out: {', '.join(sorted(skip))})" if skip else "")
          + (f"; on {text_only} of them the text differs only in lines matching {args.ignore_lines!r}"
             if ignore else ""))
    print(f"peak memory notes: {len(mem)}; summed wall A {wa:.0f} s, B {wb:.0f} s "
          f"(not a timing measurement: the runs share the host)")
    return 1 if failures else 0


def cmd_renormalize(args):
    """Rebuild `out/` and the text hashes of a finished run from its raw
    outputs, after a change to `normalize`. No solver is run."""
    out_dir = os.path.abspath(args.dir)
    meta = json.load(open(os.path.join(out_dir, "meta.json")))
    paths = dict(cells_of(meta["set"]))
    rows = read_table(out_dir)
    changed = 0
    for cell, row in rows.items():
        safe = cell.replace("/", "__")
        raw = os.path.join(out_dir, "raw", safe + ".out")
        lines = open(raw, errors="replace").read().splitlines()
        work = os.path.join(out_dir, "_work", safe)
        cnf = os.path.join(work, "in.cnf") if paths[cell].endswith(".xz") else paths[cell]
        norm = normalize(lines, [os.path.join(work, "proof.out"), cnf])
        with open(os.path.join(out_dir, "out", safe + ".txt"), "w") as f:
            f.write("\n".join(norm) + "\n")
        sha = sha_text(norm)
        if sha != row["text_sha"]:
            changed += 1
            row["text_sha"] = sha
    with open(os.path.join(out_dir, "results.tsv"), "w") as f:
        f.write("\t".join(FIELDS) + "\n")
        for cell in sorted(rows):
            f.write("\t".join(rows[cell][k] for k in FIELDS) + "\n")
    print(f"renormalized {len(rows)} cells of {out_dir}: {changed} text hashes changed")
    return 0


SAMPLE = """c ---- [ banner ] ------------------------------------------------------------
c Version X
c ---- [ parsing ] -----------------------------------------------------------
c   {cnf}
c finished parsing after {t} seconds
c structure proof {proof}.pbp derived {proof}.derived.cnf
c structure pass: 3 derived clauses (2 units), refuted, work 0K
c ---- [ solving ] -----------------------------------------------------------
c seconds switched rate     size/glue tier1 binary  remaining
c *  {t}  {mb} 0 0 0  0 0   0   0 0.0 0 0 0 0 0%   0  0  0 0%
c ---- [ result ] ------------------------------------------------------------
s UNSATISFIABLE
c ---- [ statistics ] --------------------------------------------------------
c conflicts:                               {conf}             {rate} per second
c ---- [ resources ] ---------------------------------------------------------
c maximum-resident-set-size:          {rss} bytes          4 MB
c process-time:                                              {t} seconds
c workclock ticks=131 work=131
"""


def cmd_selftest(_args):
    def text(t, mb, rss, rate, conf, cnf, proof):
        return SAMPLE.format(t=t, mb=mb, rss=rss, rate=rate, conf=conf, cnf=cnf, proof=proof).splitlines()
    a = text("0.00", "5", "4407296", "0.0", "7", "/x/a.cnf", "/x/p.out")
    b = text("12.34", "61", "9999999", "3.5", "7", "/y/long/b.cnf", "/y/q.out")
    c = text("0.00", "5", "4407296", "0.0", "8", "/x/a.cnf", "/x/p.out")
    na = normalize(a, ["/x/p.out", "/x/a.cnf"])
    nb = normalize(b, ["/y/q.out", "/y/long/b.cnf"])
    nc = normalize(c, ["/x/p.out", "/x/a.cnf"])
    assert na == nb, "times, memory and paths must not show in the normalized text"
    wide = [line.replace("seconds switched rate", "seconds   switched  rate") for line in a]
    assert normalize(wide, ["/x/p.out", "/x/a.cnf"]) == na, "header spacing must not show"
    assert normalize(["c freewalk steps=5 walk_ms=12 forms=3"], []) == ["c freewalk steps=5 walk_ms=<t> forms=3"]
    assert normalize(["c factortwin status=none work=617000 ms=12"], []) == ["c factortwin status=none work=617000 ms=<t>"]
    assert normalize(["c freewalk table_work=46 table_us=27 bonus=3 terms=12"], []) \
        == ["c freewalk table_work=46 table_us=<t> bonus=3 terms=12"], "only the wall time goes"
    assert na != nc, "a changed counter must show"
    assert counters_of(a) == {"conflicts": 7} and counters_of(c) == {"conflicts": 8}
    assert any("structure pass" in line for line in na), "pass lines stay"
    assert any(line.startswith("c * 0 0 0") for line in na), "report rows stay, without seconds and MB"
    assert peak_kb(os.getpid(), "/no/such/solver") == 0, "memory is read only from the solver itself"
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        data = os.urandom(3_000_001)
        fifo = os.path.join(d, "p")
        hasher = PipeHash(fifo)
        with open(fifo, "wb") as f:
            f.write(data)
        assert hasher.finish() == (len(data), hashlib.sha256(data).hexdigest()), "a pipe hashes as the file would"
        os.remove(fifo)
        assert PipeHash(fifo).finish() == (-1, "none"), "a pipe nothing wrote to is a missing file"
    # compare --ignore-lines: an option line may differ, and nothing else
    import contextlib
    import io
    with tempfile.TemporaryDirectory() as d:
        def table(name, lines, work="c workclock ticks=1 work=1"):
            folder = os.path.join(d, name)
            os.makedirs(os.path.join(folder, "out"))
            row = {k: "x" for k in FIELDS}
            row.update(cell="cell", workclock=work, text_sha=sha_text(lines), maxrss_kb="0", wall_s="0")
            with open(os.path.join(folder, "results.tsv"), "w") as f:
                f.write("\t".join(FIELDS) + "\n" + "\t".join(row[k] for k in FIELDS) + "\n")
            with open(os.path.join(folder, "out", "cell.txt"), "w") as f:
                f.write("\n".join(lines) + "\n")
            return folder

        def compare(x, y, ignore, skip=None):
            ns = argparse.Namespace(a=x, b=y, max_diff=3, ignore_lines=ignore)
            if skip is not None:
                ns.skip_fields = skip
            with contextlib.redirect_stdout(io.StringIO()) as out:
                rc = cmd_compare(ns)
            return rc, out.getvalue()
        given = ["c --ctlsplit=1 (different from default '0')", "c conflicts: 7", "s UNSATISFIABLE"]
        ta = table("a", given)
        tb = table("b", given[1:])                                   # the option line gone, the rest the same
        tc = table("c", ["c conflicts: 8", "s UNSATISFIABLE"])      # and a counter changed
        td = table("d", given[1:], work="c workclock ticks=2 work=2")   # the text allowed, the work not
        pattern = r"^c --ctlsplit\S* \(different from default"
        assert compare(ta, tb, "")[0] == 1, "without --ignore-lines a changed option line is a difference"
        rc, out = compare(ta, tb, pattern)
        assert rc == 0 and "on 1 of them the text differs only in lines matching" in out, out
        assert compare(ta, tc, pattern)[0] == 1, "another changed line is still a difference"
        assert compare(ta, td, pattern)[0] == 1, "a changed work-clock line is still a difference"
        # compare --skip-fields: the fields named may differ, and nothing else
        te = table("e", given[1:])
        with open(os.path.join(te, "results.tsv")) as f:
            head, row = f.read().splitlines()
        cols = row.split("\t")
        cols[FIELDS.index("proof_sha")] = "y"
        with open(os.path.join(te, "results.tsv"), "w") as f:
            f.write(head + "\n" + "\t".join(cols) + "\n")
        assert compare(tb, te, "")[0] == 1, "without --skip-fields a changed proof hash is a difference"
        rc, out = compare(tb, te, "", "proof_bytes,proof_sha")
        assert rc == 0 and "(left out: proof_bytes, proof_sha)" in out, out
        assert compare(ta, te, "", "proof_sha")[0] == 1, "a field not named is still compared (the text)"
        rc, out = compare(ta, te, pattern, "proof_sha")
        assert rc == 0, out
        assert compare(tb, te, "", "proof_sha,nonsense")[0] == 2, "an unknown field is refused"
    assert [c for c, _ in cells_of("defaultsplit")] == [c for c, _ in cells_of("split")], "the same 103 cells"
    budgets = cell_budgets()
    assert len(budgets) == 400 and min(budgets.values()) > 0, len(budgets)
    opts = stock_options()
    assert "--gauss=0" in opts and "--card=0" in opts and "--freewalk=0" in opts and "--ctlsplit=0" in opts, opts
    # kissat's own value of an option whose default the solver changed (2026-12-04)
    assert "--factorsize=5" in opts and "--factoreffort=50" in opts and "--structkara=0" in opts and "--structarithunfuse=0" in opts and "--structpair=0" in opts and "--carddemand=0" in opts and "--structmatch=0" in opts and "--structplanes=0" in opts and "--structenum=0" in opts and "--structenumwide=0" in opts and "--gausssubsumed=0" in opts and "--structparts=0" in opts
    assert all(x in opts for x in ("--structexcl=0", "--factortwin=0", "--structpartscut=0", "--freewalkswap=0", "--carddemandcover=0", "--structrelax=0", "--structtensor=0", "--structpartsequiv=0", "--freewalkrel=0", "--structdouble=0", "--structmatchtight=0", "--structmatchlift=0", "--structcancel=0", "--structexclclique=0")), opts
    print(f"selftest ok ({len(opts)} stock options: {' '.join(opts)})")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--solver", required=True)
    r.add_argument("--set", required=True, choices=sorted(DEFAULT_LIMIT))
    r.add_argument("--out", required=True)
    r.add_argument("--limit-ticks", type=int, help="work limit (0 for none); default per set")
    r.add_argument("--proof", choices=["file", "pipe"],
                   help="where the proof goes: a file, or a pipe hashed as it comes (no file kept); "
                        "default pipe for the full set, file for the others")
    r.add_argument("--options", default="", help="extra solver options, after the set's own")
    r.add_argument("--jobs", type=int, default=32)
    r.add_argument("--cores", default="", help="comma-separated cores to pin to")
    r.add_argument("--wall-limit", type=int, default=7200,
                   help="safety net in seconds; a cell that hits it is not comparable")
    r.set_defaults(func=cmd_run)
    c = sub.add_parser("compare")
    c.add_argument("a")
    c.add_argument("b")
    c.add_argument("--max-diff", type=int, default=12)
    c.add_argument("--skip-fields", default="",
                   help="comma-separated exact fields left out of the comparison (for two runs that write "
                        "their proofs in different forms, say: proof_bytes,proof_sha,pbp_bytes,pbp_sha,"
                        "derived_bytes,derived_sha)")
    c.add_argument("--ignore-lines", default="",
                   help="a regular expression: output lines matching it may differ between the two runs "
                        "(for two runs with different options, the option lines); every other field and "
                        "the rest of the text must still be equal")
    c.set_defaults(func=cmd_compare)
    n = sub.add_parser("renormalize")
    n.add_argument("dir")
    n.set_defaults(func=cmd_renormalize)
    s = sub.add_parser("selftest")
    s.set_defaults(func=cmd_selftest)
    args = ap.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
