#!/usr/bin/env python3
"""Fuzz the cutting-planes pass (--structplanes=1) through the proof gate (2026-12-09; bead
SAT-playground-d96.31.3).

The random formulas of tools/cuts_fuzz.py.  For each: the stock path without the pass gives the reference
answer; then the stock path with --structplanes=1 and a proof file.  The answers must agree; a
model is checked against the file; and an UNSATISFIABLE answer goes through tools/proof_gate.py
(VeriPB on the pass's proof, drat-trim on the search's), which must say "ok".  The summary
counts how the pass ended (refuted, model, open, none), so that one sees it was exercised.

    tools/cuts_fuzz_gate.py N [--seed S] [--solver PATH] [--extra "--opt=.. .."] [--keep DIR]
"""
import argparse
import os
import random
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import proof_gate  # noqa: E402
from cuts_fuzz import STOCK, gen, satisfied  # noqa: E402


def run(solver, cnf, opts, proof=None, timeout=120):
    e = {k: v for k, v in os.environ.items() if not k.startswith("SAT_")}
    cmd = [solver, *STOCK, *opts, cnf] + ([proof] if proof else [])
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=e)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", [], ""
    status, model = "?", []
    for line in r.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            model += [int(t) for t in line.split()[1:] if t != "0"]
    return status, model, r.stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--solver", default=os.path.join(ROOT, "solver/13-kissat-rs/target/release/sat-solver"))
    ap.add_argument("--extra", default="")
    ap.add_argument("--keep", default=None)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    extra = a.extra.split()
    tmp = a.keep or tempfile.mkdtemp(prefix="planesfuzz")
    os.makedirs(tmp, exist_ok=True)
    stats = {"sat": 0, "unsat": 0, "bad": 0, "gate_ok": 0}
    ends = {}
    for it in range(a.n):
        n, cl = gen(rng)
        path = os.path.join(tmp, f"g{it}.cnf")
        with open(path, "w") as f:
            f.write(f"p cnf {n} {len(cl)}\n")
            for c in cl:
                f.write(" ".join(map(str, c)) + " 0\n")
        proof = path + ".proof"
        for suffix in ("", ".pbp", ".derived.cnf"):
            if os.path.exists(proof + suffix):
                os.remove(proof + suffix)
        s0, m0, _ = run(a.solver, path, ["--structplanes=0", *extra])
        s1, m1, out1 = run(a.solver, path, ["--structplanes=1", *extra], proof=proof)
        m = re.search(r"^c structplanes status=(\S+)", out1, re.M)
        end = m.group(1) if m else "no-line"
        ends[end] = ends.get(end, 0) + 1
        bad = None
        if s0 != s1:
            bad = f"answers differ: {s0} without, {s1} with"
        elif s1 == "SATISFIABLE":
            stats["sat"] += 1
            if not satisfied(cl, m1):
                bad = "the model breaks a clause"
        elif s1 == "UNSATISFIABLE":
            stats["unsat"] += 1
            verdict = proof_gate.check_unsat(path, proof, 300)
            if verdict == "ok":
                stats["gate_ok"] += 1
            else:
                bad = f"the proof gate: {verdict} (the pass: {end})"
        else:
            bad = f"no answer: {s1}"
        if bad:
            stats["bad"] += 1
            print(f"BAD {path}: {bad}", flush=True)
        elif not a.keep:
            for suffix in ("", ".proof", ".proof.pbp", ".proof.derived.cnf"):
                if os.path.exists(path + suffix):
                    os.remove(path + suffix)
    print(stats, ends)
    sys.exit(1 if stats["bad"] else 0)


if __name__ == "__main__":
    main()
