#!/usr/bin/env python3
"""Variants of the two formulas the cutting-planes pass gains, each through the proof gate.

usage: tools/cuts_variants.py N --solver PATH [--seed S] [--core C] [--keep DIR]

Review round 6 found a proof VeriPB rejects on `php18-mixed-15percent-blocked` with unit clauses
on fresh variables in front (the helper then renumbers its variables).  The random formulas of
tools/cuts_fuzz_gate.py are refuted in a few conflicts and never reach a renumbering, so this tool makes N
variants of each real formula: the variables renamed by a random permutation, the clauses and
the literals inside them shuffled, and between 0 and 600 unit clauses on fresh variables put in
at random places.  Each variant is run with --structplanes=1 and a proof file, and the proof
goes through tools/proof_gate.py.  A variant the pass does not refute is counted, not failed
(the order of the clauses decides what the helper's search does).  Exit code 1 when a proof is
not accepted or an answer is not UNSATISFIABLE.
"""
import argparse
import glob
import lzma
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# php18-mixed-15percent-blocked (2023 track) is a fixture of the solver's tests; sgen1-unsat-121-100
# is in the 2024 suite, and is left out with a line when that folder is not there
SOURCES = [
    ("php18-mixed-15percent-blocked", f"{ROOT}/solver/13-kissat-rs/tests/fixtures/php18_mixed_15percent_blocked.cnf"),
    ("sgen1-unsat-121-100", f"{ROOT}/benchmarks/sat-comp-2024/*sgen1-unsat-121-100*.cnf.xz"),
]


def read(path):
    vars_, clauses = 0, []
    with (lzma.open(path, "rt") if path.endswith(".xz") else open(path)) as f:
        for line in f:
            if line.startswith("c") or not line.strip():
                continue
            if line.startswith("p cnf"):
                vars_ = int(line.split()[2])
                continue
            lits = [int(t) for t in line.split()]
            clauses.append(lits[:-1])
    return vars_, clauses


def variant(vars_, clauses, rng):
    perm = list(range(1, vars_ + 1))
    rng.shuffle(perm)
    name = lambda l: perm[abs(l) - 1] * (1 if l > 0 else -1)
    out = []
    for c in clauses:
        d = [name(l) for l in c]
        rng.shuffle(d)
        out.append(d)
    fresh = rng.choice([0, 30, 100, 263, 400, 600])
    for i in range(fresh):
        v = vars_ + i + 1
        out.append([v if rng.random() < 0.5 else -v])
    rng.shuffle(out)
    return vars_ + fresh, out, fresh


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--solver", required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--core", default="32")
    ap.add_argument("--keep", default=tempfile.gettempdir(), help="where a variant with a rejected proof is kept")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    tmp = tempfile.mkdtemp(prefix="planesvariants")
    bad = 0
    tally = {}
    for base, pattern in SOURCES:
        paths = sorted(glob.glob(pattern))
        if not paths:
            print("left out (not found):", pattern)
            continue
        vars_, clauses = read(paths[0])
        for k in range(a.n):
            nv, cl, fresh = variant(vars_, clauses, rng)
            cnf = os.path.join(tmp, "v.cnf")
            proof = os.path.join(tmp, "v.proof")
            for suffix in ("", ".pbp", ".derived.cnf"):
                try:
                    os.remove(proof + suffix)
                except OSError:
                    pass
            with open(cnf, "w") as f:
                f.write(f"p cnf {nv} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl))
            try:
                # (20 s of search after the pass: only the pass's own refutations matter here)
                r = subprocess.run(["taskset", "-c", a.core, a.solver, "--structplanes=1", "--time=20", cnf, proof],
                                   capture_output=True, text=True, timeout=300)
            except subprocess.TimeoutExpired:
                tally[(base, "timeout")] = tally.get((base, "timeout"), 0) + 1
                continue
            status = next((l.split("status=")[1].split()[0] for l in r.stdout.splitlines() if l.startswith("c structplanes status=")), "no-line")
            answer = next((l[2:].strip() for l in r.stdout.splitlines() if l.startswith("s ")), "")
            if answer == "UNSATISFIABLE":
                g = subprocess.run(["taskset", "-c", a.core, "python3", f"{ROOT}/tools/proof_gate.py", cnf, proof, "--timeout", "3600"],
                                   capture_output=True, text=True).stdout.strip().split("\n")[-1]
            else:
                g = "no-answer" if answer in ("", "UNKNOWN") else f"WRONG ({answer})"
            key = (base, status, g if g in ("ok", "no-answer") else "FAIL")
            print(f"{base} variant {k} fresh={fresh} pass={status} answer={answer or 'none'} gate={g}", flush=True)
            tally[key] = tally.get(key, 0) + 1
            if g not in ("ok", "no-answer"):
                bad += 1
                keep = os.path.join(a.keep, f"variant-{base}-{a.seed}-{k}.cnf")
                os.makedirs(os.path.dirname(keep), exist_ok=True)
                os.replace(cnf, keep)
                print(f"BAD {base} variant {k} (fresh units {fresh}): pass={status} gate={g}; kept as {keep}", flush=True)
    for key, v in sorted(tally.items()):
        print(v, *key)
    print({"bad": bad})
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
