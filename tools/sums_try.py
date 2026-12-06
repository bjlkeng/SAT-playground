#!/usr/bin/env python3
"""The counts the solver reads out of a formula, handed to a solver that reasons with sums.

A yardstick, no part of the solver (2026-12-05; the owner chose this as a first step for the
scheduling formulas written with counts, the largest class the default leaves unsolved).

The question: our count reader finds, in a file of clauses, the counts the clauses were made
from ("at least 3 of these 40", "at most one of these 12").  Our search then uses them one
propagation at a time.  A pseudo-Boolean solver can do more with a count: it adds counts up and
divides (cutting planes), which refutes ten pigeons in nine holes at once where clause learning
needs time that doubles with every pigeon.  Does that solve the formulas we do not?

  sums_try.py read FILE.cnf[.xz] --json OUT [--solver P]
      Runs the solver's readers on the file (the test hook SAT_CARD_READ_CHECK, the stock path
      with the count engine on, no search) and writes what they return: every count as
      [need, literals] ("at least `need` of these literals are true"), and of every grid the
      columns (literals of which at most one is true) and the rows (clauses).

  sums_try.py solve FILE.cnf[.xz] --arm ARM --engine ENGINE [--reading JSON] [--wsums JSON]
                    [--timeout S] [--solver P] [--seed N]
      One run, one JSON line.  Arms, each a model the engine gets:
        clauses   the file's clauses and nothing else (what the engine does with the file)
        counts    the clauses, and every count and every column of the reading as one
                  constraint each (they follow from the clauses, so the answer is the file's)
        native    as counts, without the two-literal clauses a column says already ("not
                  both" for two literals of one column).  The same formula: the columns
                  follow from the file and give those clauses back.  This is the arm that
                  lets the engine reason with the sums: with the pairs left in, it explains
                  every step by a pair and learns clauses, as the selftest's pigeons show
                  (the arm counts: no answer in 60 s; this arm: at once)
        relaxed   as native, and without every clause over a variable that no count, column
                  or row of the reading names (the bookkeeping of the encodings, as far as
                  the reader saw through them).  A weaker formula: when it has no model the
                  file has none, and a model of it is a model of the file only if the
                  solver (--solver, 300 s) can fill in the left-out variables; the filled
                  model is then checked against the file.  When it cannot, the run says
                  NOT-EXTENDED and is no answer
      --wsums JSON adds, to any arm, for every machine "the durations of my jobs add up to
      at most my room" from tools/wsum_read.py's reading (`read FILE --json`): for the
      machine-scheduling files, whose sums are weighted.  The arm is then named ARM+wsums.
      Engines: exact (Exact 2.2.1, cutting planes; ~/.cache/sat13-pb/venv) and cpsat (OR-Tools
      CP-SAT with one worker; ~/.cache/sat13-cpsat/venv).  Run it with that venv's Python.
      A model is checked against every clause of the file before it is called a model.  An
      UNSAT answer is the engine's word: no proof is written or checked.

  sums_try.py batch JOBS.tsv OUT_DIR [--jobs N] [--timeout S]
      JOBS.tsv: file, arm, engine, reading, wsums and, if wanted, a seed for the engine (tab
      separated, a head line; `-` for none; the arm without "+wsums").
      Runs them N at a time, each on a core of its own (the harness's layout: 0-15, 18-33),
      16 GiB of address space each, and appends each result to OUT_DIR/results.jsonl.  A job
      whose line is there already is not run again.

  sums_try.py selftest
      Ten pigeons in nine holes, written with pairs: the reading has the nine columns, the
      arms `native` and `relaxed` refute it at once with both engines, and nine pigeons give a
      model that passes the check.  A wrong model is refused.

The 2026 holdout is never read: a file whose path names it is refused.
"""
import argparse
import json
import lzma
import os
import re
import resource
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PY = {"exact": os.path.expanduser("~/.cache/sat13-pb/venv/bin/python"),
      "cpsat": os.path.expanduser("~/.cache/sat13-cpsat/venv/bin/python")}
ARMS = ("clauses", "counts", "native", "relaxed")
COUNT = re.compile(r"^c cardread (\w+) n=(\d+) need=(-?\d+) lits=\[(.*)\]$")
GRID = re.compile(r"^c gridread rows=(\d+) cols=(\d+) rowlits=(\[.*\]) collits=(\[.*\])$")


def refuse_holdout(path):
    if "sat-comp-2026" in os.path.realpath(path):
        sys.exit(f"{path}: the 2026 holdout is never read")


def read_cnf(path):
    """(number of variables, clauses) of a DIMACS file, plain or .xz."""
    refuse_holdout(path)
    opener = lzma.open if path.endswith(".xz") else open
    nvars, clauses, cur = 0, [], []
    with opener(path, "rt", errors="replace") as f:
        for line in f:
            if line.startswith("p "):
                nvars = int(line.split()[2])
            elif line.startswith("%"):
                break                      # the SATLIB end marker: the "0" after it is no clause
            elif line[:1] == "c" or not line.strip():
                continue
            else:
                for tok in line.split():
                    v = int(tok)
                    if v:
                        cur.append(v)
                    else:
                        clauses.append(cur)
                        cur = []
    for c in clauses:
        for l in c:
            nvars = max(nvars, abs(l))
    return nvars, clauses


def model_ok(clauses, value):
    """True when `value` (variable -> bool, a missing one is false) satisfies every clause."""
    return all(any(value.get(abs(l), False) == (l > 0) for l in c) for c in clauses)


# ---------------------------------------------------------------------- read

def cmd_read(a):
    refuse_holdout(a.file)
    sys.path.insert(0, HERE)
    from card_read_check import STOCK       # the one stock option list of the count reader's tools
    solver = a.solver or os.path.join(ROOT, "solver", "13-kissat-rs", "target", "release", "sat-solver")
    with tempfile.TemporaryDirectory() as d:
        cnf = a.file
        if cnf.endswith(".xz"):
            cnf = os.path.join(d, "f.cnf")
            with lzma.open(a.file) as src, open(cnf, "wb") as dst:
                dst.write(src.read())
        env = {k: v for k, v in os.environ.items() if not k.startswith("SAT_")}
        env["SAT_CARD_READ_CHECK"] = os.path.join(d, "check.pbp")
        p = subprocess.run([solver, "-q", *STOCK, "--card=1", "--conflicts=0", cnf],
                           capture_output=True, text=True, env=env, timeout=a.timeout)
    counts, cols, rows, forms, lines = [], [], [], {}, []
    for line in p.stdout.splitlines():
        m = COUNT.match(line)
        if m:
            lits = [int(x) for x in m.group(4).split(",") if x.strip()]
            if len(lits) != int(m.group(2)):
                sys.exit(f"a count line with {len(lits)} literals that says n={m.group(2)}")
            counts.append([int(m.group(3)), lits])
            forms[m.group(1)] = forms.get(m.group(1), 0) + 1
            continue
        m = GRID.match(line)
        if m:
            cols += json.loads(m.group(4))
            rows += json.loads(m.group(3))
        elif line.startswith("c cardread") or line.startswith("c gridread"):
            lines.append(line)
    if p.returncode not in (0, 10, 20):
        sys.exit(f"the reader's run ended with exit {p.returncode}: {p.stderr[-500:]}")
    out = {"file": os.path.basename(a.file), "counts": counts, "cols": cols, "rows": rows, "forms": forms,
           "notes": lines}
    with open(a.json, "w") as f:
        json.dump(out, f)
    sizes = sorted(len(c[1]) for c in counts)
    print(f"{os.path.basename(a.file)}: {len(counts)} counts {forms}"
          + (f", {sizes[0]} to {sizes[-1]} literals" if sizes else "")
          + f"; {len(cols)} columns, {len(rows)} rows; notes: {' | '.join(lines)[:300]}")


# --------------------------------------------------------------------- solve

def constraints(a, nvars, clauses):
    """The model of an arm: (the clauses it keeps, the constraints beyond them, the variables it
    leaves out or None).  A constraint is (terms, low, high): low <= sum(coefficient * variable)
    <= high with None for no bound, over variable numbers."""
    extra = []
    left_out = None

    def at_least(lits, need):                      # at least `need` of these literals are true
        neg = sum(1 for l in lits if l < 0)
        extra.append(([(1 if l > 0 else -1, abs(l)) for l in lits], need - neg, None))

    if a.arm != "clauses":
        rd = json.load(open(a.reading))
        for need, lits in rd["counts"]:
            if any(abs(l) > nvars for l in lits) or len({abs(l) for l in lits}) != len(lits):
                sys.exit("a count over a variable the file does not have, or over one twice")
            at_least(lits, need)
        cols = sorted({tuple(sorted(c)) for c in rd["cols"]})
        for lits in cols:                          # at most one of these: at least n-1 of their negations
            at_least([-l for l in lits], len(lits) - 1)
        if a.arm in ("native", "relaxed"):
            where = {}                             # literal -> the columns it is in
            for i, lits in enumerate(cols):
                for l in lits:
                    where.setdefault(l, set()).add(i)
            empty = set()

            def said(c):                           # a two-literal clause "not both" of one column
                return len(c) == 2 and not where.get(-c[0], empty).isdisjoint(where.get(-c[1], empty))

            clauses = [c for c in clauses if not said(c)]
        if a.arm == "relaxed":
            named = {abs(l) for _, lits in rd["counts"] for l in lits}
            named |= {abs(l) for group in (rd["cols"], rd["rows"]) for lits in group for l in lits}
            if a.wsums:
                named |= {v for job in json.load(open(a.wsums))["bare"]["jobs"] for v in job["vars"]}
            left_out = set(range(1, nvars + 1)) - named
            clauses = [c for c in clauses if not any(abs(l) in left_out for l in c)]
    if a.wsums:
        bp = json.load(open(a.wsums))["bare"]
        for p, room in enumerate(bp["rooms"]):
            terms = [(job["duration"], v) for job in bp["jobs"] for q, v in zip(job["machines"], job["vars"]) if q == p]
            if any(c <= 0 or not (0 < v <= nvars) for c, v in terms):
                sys.exit("a weighted sum with a duration that is not positive, or over no variable of the file")
            extra.append((terms, None, room))
    return clauses, extra, left_out


def fill_in(a, cnf_clauses, nvars, value, left_out):
    """A model of the file that agrees with `value` on every variable that was not left out, found
    by the solver with those variables given as unit clauses; None and the reason when there is
    none or the solver's time (300 s) runs out."""
    solver = a.solver or os.path.join(ROOT, "solver", "13-kissat-rs", "target", "release", "sat-solver")
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "fill.cnf")
        units = [v if value.get(v, False) else -v for v in range(1, nvars + 1) if v not in left_out]
        with open(path, "w") as f:
            f.write(f"p cnf {nvars} {len(cnf_clauses) + len(units)}\n")
            for c in cnf_clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
            for u in units:
                f.write(f"{u} 0\n")
        try:
            p = subprocess.run([solver, "-q", path], capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired:
            return None, "timeout"
    if "s SATISFIABLE" not in p.stdout:
        return None, "unsat" if "s UNSATISFIABLE" in p.stdout else f"exit {p.returncode}"
    full = {}
    for line in p.stdout.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                if int(tok):
                    full[abs(int(tok))] = int(tok) > 0
    return full, "filled"


def run_exact(nvars, clauses, extra, timeout, seed):
    import exact
    s = exact.Exact([("seed", str(seed))] if seed is not None else [])
    names = [f"x{v}" for v in range(nvars + 1)]
    for v in range(1, nvars + 1):
        s.addVariable(names[v])
    for c in clauses:
        neg = sum(1 for l in c if l < 0)
        s.addConstraint([(1 if l > 0 else -1, names[abs(l)]) for l in c], True, 1 - neg)
    for terms, low, high in extra:
        s.addConstraint([(c, names[v]) for c, v in terms], low is not None, low or 0, high is not None, high or 0)
    built = time.time()
    state = s.runFull(False, timeout)
    stats = dict(s.getStats())
    info = {"conflicts": int(stats.get("conflicts", 0)), "built_at": built,
            "learned_cardinalities": int(stats.get("learned cardinalities", 0)),
            "learned_general": int(stats.get("learned general constraints", 0)),
            "learned_clauses": int(stats.get("learned clauses", 0))}
    if state == "SAT" or s.hasSolution():
        vals = s.getLastSolutionFor(names[1:])
        return "SATISFIABLE", {v + 1: bool(x) for v, x in enumerate(vals)}, info
    return {"UNSAT": "UNSATISFIABLE", "INCONSISTENT": "UNSATISFIABLE"}.get(state, "UNKNOWN:" + state), None, info


def run_cpsat(nvars, clauses, extra, timeout, seed):
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    x = [None] + [m.NewBoolVar(f"x{v}") for v in range(1, nvars + 1)]
    for c in clauses:
        m.AddBoolOr([x[l] if l > 0 else x[-l].Not() for l in c])
    for terms, low, high in extra:
        e = sum(c * x[v] for c, v in terms)
        if low is not None:
            m.Add(e >= low)
        if high is not None:
            m.Add(e <= high)
    sv = cp_model.CpSolver()
    sv.parameters.num_search_workers = 1
    if seed is not None:
        sv.parameters.random_seed = seed
    sv.parameters.max_time_in_seconds = timeout
    built = time.time()
    st = sv.Solve(m)
    info = {"conflicts": int(sv.NumConflicts()), "built_at": built}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return "SATISFIABLE", {v: bool(sv.Value(x[v])) for v in range(1, nvars + 1)}, info
    return ("UNSATISFIABLE" if st == cp_model.INFEASIBLE else "UNKNOWN:" + sv.StatusName(st)), None, info


def cmd_solve(a):
    t0 = time.time()
    nvars, clauses = read_cnf(a.file)
    kept, extra, left_out = constraints(a, nvars, clauses)
    status, value, info = (run_exact if a.engine == "exact" else run_cpsat)(nvars, kept, extra, a.timeout, a.seed)
    solve_seconds = round(time.time() - info.pop("built_at"), 2)
    ok = None
    if status == "SATISFIABLE" and left_out:
        value, how = fill_in(a, clauses, nvars, value, left_out)
        info["fill"] = how
        if value is None:
            status = f"NOT-EXTENDED({how})"
    if status == "SATISFIABLE":
        ok = model_ok(clauses, value)                  # against the file's clauses, all of them
        if not ok:
            status = "BAD-MODEL"
    out = {"file": os.path.basename(a.file), "arm": a.arm + ("+wsums" if a.wsums else ""), "engine": a.engine,
           "seed": "default" if a.seed is None else str(a.seed), "status": status, "model_checked": ok, "seconds": round(time.time() - t0, 2),
           "solve_seconds": solve_seconds, "variables": nvars, "clauses": len(clauses), "kept_clauses": len(kept),
           "left_out_variables": len(left_out) if left_out is not None else 0, "added": len(extra), **info}
    print(json.dumps(out), flush=True)


# --------------------------------------------------------------------- batch

def cmd_batch(a):
    import concurrent.futures
    os.makedirs(a.out, exist_ok=True)
    res = os.path.join(a.out, "results.jsonl")
    done = set()
    if os.path.exists(res):
        for line in open(res):
            r = json.loads(line)
            done.add((r["file"], r["arm"], r["engine"], r.get("seed", "default")))
    jobs = []
    for i, line in enumerate(open(a.jobs).read().splitlines()[1:]):
        f, arm, engine, reading, wsums, seed = (line.split("\t") + ["-"])[:6]
        try:                                   # the seed as `solve` records it: "02" is 2
            seed = "default" if seed == "-" else str(int(seed))
        except ValueError:
            sys.exit(f"{a.jobs}, line {i + 2}: the seed {seed!r} is no whole number")
        if (os.path.basename(f), arm + ("+wsums" if wsums != "-" else ""), engine, seed) not in done:
            jobs.append((f, arm, engine, reading, wsums, seed))
    cores = ([int(c) for c in a.cores.split(",")] if a.cores else list(range(0, 16)) + list(range(18, 34)))[:a.n]
    free = list(reversed(cores))
    print(f"{len(jobs)} jobs to run, {len(done)} done before, {len(cores)} at a time", flush=True)

    def one(job):
        f, arm, engine, reading, wsums, seed = job
        core = free.pop()
        cmd = [PY[engine], os.path.abspath(__file__), "solve", f, "--arm", arm, "--engine", engine,
               "--timeout", str(a.timeout)]
        if a.solver:
            cmd += ["--solver", a.solver]
        if seed != "default":
            cmd += ["--seed", seed]
        if reading != "-":
            cmd += ["--reading", reading]
        if wsums != "-":
            cmd += ["--wsums", wsums]

        def limits():
            resource.setrlimit(resource.RLIMIT_AS, (16 << 30, 16 << 30))
            os.sched_setaffinity(0, {core})
            os.setsid()

        t0 = time.time()
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=limits)
        try:
            out, err = p.communicate(timeout=a.timeout + 900)       # the engine's own limit first
            line = out.strip().splitlines()[-1] if out.strip() else ""
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, 9)
            p.communicate()
            line, err = "", "killed after the outer limit"
        finally:
            free.append(core)
        try:
            r = json.loads(line)
        except ValueError:
            r = {"file": os.path.basename(f), "arm": arm + ("+wsums" if wsums != "-" else ""), "engine": engine,
                 "seed": seed,
                 "status": f"NO-RESULT(exit {p.returncode})", "seconds": round(time.time() - t0, 2),
                 "error": (err or "")[-300:]}
        with open(res, "a") as out_f:
            out_f.write(json.dumps(r) + "\n")
        print(r["file"][:50], arm, engine, seed, r["status"], r["seconds"], flush=True)

    with concurrent.futures.ThreadPoolExecutor(len(cores)) as pool:
        list(pool.map(one, jobs))
    print("batch ended", flush=True)


# ------------------------------------------------------------------ selftest

def cmd_selftest(a):
    assert model_ok([[1, -2], [2, 3]], {1: True, 3: True})
    assert not model_ok([[1, -2], [2, 3]], {1: False, 2: True})         # a wrong model is refused
    with tempfile.TemporaryDirectory() as d:                             # the SATLIB ending is no empty clause
        with open(os.path.join(d, "satlib.cnf"), "w") as f:
            f.write("c a comment\np cnf 2 2\n1 -2 0\n2\n0\n%\n0\n\n")
        assert read_cnf(os.path.join(d, "satlib.cnf")) == (2, [[1, -2], [2]])
    solver = a.solver or os.path.join(ROOT, "solver", "13-kissat-rs", "target", "release", "sat-solver")
    with tempfile.TemporaryDirectory() as d:
        def write(name, nvars, clauses):
            path = os.path.join(d, name)
            with open(path, "w") as f:
                f.write(f"p cnf {nvars} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
            return path

        def php(pigeons, holes):
            x = lambda p, h: p * holes + h + 1
            cl = [[x(p, h) for h in range(holes)] for p in range(pigeons)]
            cl += [[-x(p, h), -x(q, h)] for h in range(holes) for p in range(pigeons) for q in range(p + 1, pigeons)]
            return pigeons * holes, cl

        me = os.path.abspath(__file__)
        for name, (nv, cl), want in (("php-10-9.cnf", php(10, 9), "UNSATISFIABLE"),
                                     ("php-9-9.cnf", php(9, 9), "SATISFIABLE")):
            path = write(name, nv, cl)
            rd = os.path.join(d, name + ".json")
            subprocess.run([sys.executable, me, "read", path, "--json", rd, "--solver", solver], check=True,
                           stdout=subprocess.DEVNULL)
            got = json.load(open(rd))
            holes = 9
            assert len(got["cols"]) == holes, (name, len(got["cols"]), got["notes"])
            for engine in ("exact", "cpsat"):
                for arm in ("native", "relaxed"):
                    p = subprocess.run([PY[engine], me, "solve", path, "--arm", arm, "--engine", engine,
                                        "--reading", rd, "--timeout", "60", "--solver", solver],
                                       capture_output=True, text=True)
                    r = json.loads(p.stdout.strip().splitlines()[-1])
                    assert r["status"] == want and r["added"] == holes, (name, engine, arm, r, p.stderr[-300:])
                    assert r["model_checked"] is (True if want == "SATISFIABLE" else None), r
                    assert r["kept_clauses"] == (10 if "10" in name else 9), r       # the pigeons' clauses only
                    assert r["solve_seconds"] < 30, r
    print("selftest ok")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("read")
    p.add_argument("file")
    p.add_argument("--json", required=True)
    p.add_argument("--solver")
    p.add_argument("--timeout", type=float, default=1800)
    p.set_defaults(func=cmd_read)
    p = sub.add_parser("solve")
    p.add_argument("file")
    p.add_argument("--arm", choices=ARMS, required=True)
    p.add_argument("--engine", choices=sorted(PY), required=True)
    p.add_argument("--reading")
    p.add_argument("--wsums")
    p.add_argument("--solver", help="for the arm relaxed: the solver that fills in the left-out variables")
    p.add_argument("--seed", type=int, help="a seed for the engine (its own default when left out)")
    p.add_argument("--timeout", type=float, default=1800)
    p.set_defaults(func=cmd_solve)
    p = sub.add_parser("batch")
    p.add_argument("jobs")
    p.add_argument("out")
    p.add_argument("--jobs", dest="n", type=int, default=32, help="runs at a time, at most 32")
    p.add_argument("--timeout", type=float, default=1800)
    p.add_argument("--solver")
    p.add_argument("--cores", help="the cores to use, comma separated (the harness's layout when left out)")
    p.set_defaults(func=cmd_batch)
    p = sub.add_parser("selftest")
    p.add_argument("--solver")
    p.set_defaults(func=cmd_selftest)
    a = ap.parse_args()
    if a.cmd == "solve" and (a.arm == "clauses") == bool(a.reading):
        sys.exit("--reading goes with every arm but clauses")
    if a.cmd == "batch" and not 1 <= a.n <= 32:
        sys.exit("--jobs is 1 to 32 (the cap on solver processes)")
    a.func(a)


if __name__ == "__main__":
    main()
