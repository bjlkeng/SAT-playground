#!/usr/bin/env python3
"""Fuzz the cutting-planes engine against the solver without it (2026-12-09; bead
SAT-playground-d96.31.1).

A random formula: P items and H slots, variable x(i, j) = "item i is in slot j".  Each item needs
at least 1 or 2 of a random subset of the slots (need 1: one clause; need 2 of n: the n clauses
of n - 1 literals).  Each slot holds at most one item (pair clauses), or at most two (every
triple gets a clause), at random.  A few random two- and three-literal clauses on top.  Sizes
are drawn so that about half the formulas have a model.

For each formula: the stock path with --cuts=0 and with --cuts=1 must give the same answer; a
model is checked against the file; and when there is a model, a third run has the engine check
every constraint it learns against it (SAT_CUTS_MODEL; a broken one ends that run with exit
code 99).  Prints one line a disagreement and a summary.

    tools/cuts_fuzz.py N [--seed S] [--solver PATH] [--keep DIR] [--extra "--opt=.. .."]
"""
import argparse
import itertools
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

STOCK = ("--structsym=0 --structparity=0 --structcount=0 --structarith=0 --structsort=0 --structdiv=0 "
         "--structdd=0 --gauss=0 --card=0 --structpoints=0 --freewalk=0 --ctlsplit=0 --structarithunfuse=0 "
         "--structkara=0 --factorsize=5 --factoreffort=50 --structpair=0 --carddemand=0 --structmatch=0 --structplanes=0 --structenum=0 --structenumwide=0 --gausssubsumed=0 --structparts=0 --structexcl=0 --factortwin=0 --structpartscut=0 --freewalkswap=0 --carddemandcover=0 --structrelax=0 --structtensor=0 --structpartsequiv=0 --freewalkrel=0 --structdouble=0 --structmatchtight=0 --structmatchlift=0 --structcancel=0 --structexclclique=0").split()


def gen(rng):
    p = rng.randint(4, 9)
    h = rng.randint(3, 9)
    x = lambda i, j: i * h + j + 1
    cl = []
    for i in range(p):
        slots = [j for j in range(h) if rng.random() < 0.85] or [rng.randrange(h)]
        need = 2 if (len(slots) >= 3 and rng.random() < 0.4) else 1
        lits = [x(i, j) for j in slots]
        if need == 1:
            cl.append(lits)
        else:
            for skip in range(len(lits)):
                cl.append([l for k, l in enumerate(lits) if k != skip])
    for j in range(h):
        col = [x(i, j) for i in range(p)]
        if rng.random() < 0.8:
            for a, b in itertools.combinations(col, 2):
                cl.append([-a, -b])
        else:
            for t in itertools.combinations(col, 3):
                cl.append([-a for a in t])
    n = p * h
    for _ in range(rng.randint(0, n // 2)):
        k = rng.choice([2, 3])
        vs = rng.sample(range(1, n + 1), min(k, n))
        cl.append([v if rng.random() < 0.5 else -v for v in vs])
    return n, cl


def run(solver, cnf, opts, env=None, timeout=60):
    e = dict(os.environ)
    for k in list(e):
        if k.startswith("SAT_"):
            del e[k]
    if env:
        e.update(env)
    try:
        r = subprocess.run([solver, *STOCK, *opts, cnf], capture_output=True, text=True, timeout=timeout, env=e)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", [], "", 0
    status = "?"
    model = []
    for line in r.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            model += [int(t) for t in line.split()[1:] if t != "0"]
    return status, model, r.stdout, r.returncode


def satisfied(cl, model):
    m = set(model)
    return all(any(l in m for l in c) for c in cl)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--solver", default=os.path.join(ROOT, "solver/13-kissat-rs/target/release/sat-solver"))
    ap.add_argument("--keep", default=None)
    ap.add_argument("--extra", default="")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    extra = a.extra.split()
    tmp = a.keep or tempfile.mkdtemp(prefix="cutsfuzz")
    os.makedirs(tmp, exist_ok=True)
    stats = {"sat": 0, "unsat": 0, "bad": 0, "kept": 0, "analyses": 0, "attached": 0, "engine_props": 0}
    for it in range(a.n):
        n, cl = gen(rng)
        path = os.path.join(tmp, f"f{it}.cnf")
        with open(path, "w") as f:
            f.write(f"p cnf {n} {len(cl)}\n")
            for c in cl:
                f.write(" ".join(map(str, c)) + " 0\n")
        s0, m0, _, _ = run(a.solver, path, ["--cuts=0", *extra])
        s1, m1, out1, _ = run(a.solver, path, ["--cuts=1", *extra])
        bad = None
        if s0 != s1:
            bad = f"answers differ: {s0} without, {s1} with"
        elif s0 == "SATISFIABLE":
            stats["sat"] += 1
            if not satisfied(cl, m0) or not satisfied(cl, m1):
                bad = "a model breaks a clause"
            else:
                mp = path + ".model"
                with open(mp, "w") as f:
                    f.write(" ".join(map(str, m0)) + "\n")
                s2, _, out2, rc2 = run(a.solver, path, ["--cuts=1", *extra], env={"SAT_CUTS_MODEL": mp})
                if rc2 == 99 or "BROKEN" in out2 or s2 != "SATISFIABLE":
                    bad = f"the model check: exit {rc2}, {s2}"
                elif " 0 of " not in next((l for l in out2.splitlines() if "cuts model check:" in l), " 0 of "):
                    bad = "a recovered constraint is broken by the model"
        elif s0 == "UNSATISFIABLE":
            stats["unsat"] += 1
        else:
            bad = f"no answer: {s0}"
        for line in out1.splitlines():
            if line.startswith("c cuts recovered="):
                kv = dict(t.split("=") for t in line.split()[2:])
                stats["attached"] += 1
                stats["kept"] += int(kv["kept"])
                stats["analyses"] += int(kv["analyses"])
                stats["engine_props"] += int(kv["propagations"])
                # (review round 7: work the engine did and never put on the clock)
                if int(kv.get("pending", 0)) != 0 and not bad:
                    bad = f"work pending at the exit: {kv['pending']}"
        if bad:
            stats["bad"] += 1
            print(f"BAD {path}: {bad}", flush=True)
        elif not a.keep:
            os.remove(path)
            if os.path.exists(path + ".model"):
                os.remove(path + ".model")
    print(stats)
    sys.exit(1 if stats["bad"] else 0)


if __name__ == "__main__":
    main()
