#!/usr/bin/env python3
"""A checked proof that a forced-row weighing formula with an odd weighing has no model.

The `oddball_*_ttf` formulas (the weighing puzzle with ball b forced into row
b + 1, see tools/oddball_read.py) mostly have no model for one reason: the
forced rows fix which balls are on the scale in every weighing, the balls on
the scale stand in pairs (one left, one right), and in some weighing the
number of balls on the scale is odd.  A search has to try pairings to see
that; counting sees it at once.  This tool writes the counting argument as a
VeriPB proof (cutting planes) and has VeriPB check it against the formula.

The proof, for the odd weighing w and the set S of balls on the scale in it:
  1. Every pair of a ball of S with a ball outside S is false: a rup step
     each (the other ball's forced row and "on the scale in a balancing
     weighing: not this row").  Then for every ball b of S the clause "b
     stands in one of its pairs with another ball of S": a rup step (its
     forced row and "off the scale in a tipping weighing: not this row").
  2. For every ball b of S and every two of its pairs within S the clause
     "not both": a rup step each (the formula's own at-most-one, whatever
     its encoding, as long as propagation sees it).
  3. From the clauses of 2, "at most one of b's pairs" as one inequality:
     the usual derivation, one more pair at a time (multiply, add the pair's
     clauses, divide and round up).
  4. Add the inequalities of 1 over S: every pair variable is counted for
     both its balls, so twice the number of pairs is at least |S|; halve and
     round up.  Add those of 3 the same way: twice the number of pairs is at
     most |S|; halve and round the other way.  The two contradict when |S| is
     odd.
With one ball alone on the scale the proof ends in step 1: that ball's clause
has no literal left, which is the contradiction, and there is nothing to
count.

  oddball_odd_proof.py FILE [--out DIR] [--veripb PATH]
  oddball_odd_proof.py selftest [--veripb PATH]

Writes DIR/<name>.pbp and a tampered copy that leaves one ball out of the
sums (with one ball alone on the scale: that leaves one of its pairs with a
ball off the scale open).  VeriPB must reject the copy.  Checks both, prints
the verdicts.  Exit 0 when the proof is accepted and the tampered one
rejected.  `selftest` does that for three toys of tools/oddball_read.py: 3
and 5 balls on the scale in the odd weighing, and 1.
"""
import argparse
import itertools
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oddball_read as o  # noqa: E402

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
DEFAULT_VERIPB = os.path.join(ROOT, "tools", "checkers", "VeriPB", "target", "release", "veripb")


class Proof:
    """The lines of a proof and the id the next constraint gets (the input
    clauses have ids 1..m; every rup and pol step makes one constraint)."""

    def __init__(self, clauses):
        self.lines = ["pseudo-Boolean proof version 3.0"]
        self.next_id = clauses + 1

    def step(self, line):
        self.lines.append(line)
        self.next_id += 1
        return self.next_id - 1

    def rup(self, lits):
        return self.step("rup " + " ".join(f"1 {'~' if l < 0 else ''}x{abs(l)}" for l in lits) + " >= 1 ;")

    def pol(self, expr):
        return self.step(f"pol {expr} ;")


def write_proof(pz, w, on, clauses, path, tampered=False):
    """The proof, or with `tampered` a copy with a hole that VeriPB must
    reject: one ball left out of the sums, or, with one ball alone on the
    scale (no sums then), one of its pairs with a ball off the scale not
    ruled out."""
    p = Proof(clauses)
    alo, amo = [], []
    off = [c for c in range(pz.n) if c not in on]
    alone = len(on) == 1
    for b in on:                             # a ball off the scale stands in no pair
        for c in off[:-1] if tampered and alone else off:
            p.rup([-pz.pvar(w, b, c)])
            p.rup([-pz.pvar(w, c, b)])
    if alone:
        # One ball alone on the scale has no other ball to stand opposite.
        # "It stands in one of its pairs with another ball on the scale" is
        # then the clause of no literals, which the closing rup step derives
        # from the steps above: the contradiction, with nothing to count.
        p.lines += ["rup >= 1 ;", "output NONE ;", "conclusion UNSAT ;", "end pseudo-Boolean proof ;"]
        with open(path, "w") as f:
            f.write("\n".join(p.lines) + "\n")
        return len(p.lines)
    leave_out = on[-1] if tampered else None
    for b in on:
        star = [pz.pvar(w, b, x) for x in on if x != b] + [pz.pvar(w, x, b) for x in on if x != b]
        alo.append(p.rup(star))
        pair = {}
        for i, j in itertools.combinations(range(len(star)), 2):
            pair[i, j] = p.rup([-star[i], -star[j]])
        cur = pair[0, 1]                     # not x0 + not x1 >= 1
        for i in range(2, len(star)):        # ... + not xi >= i
            cur = p.pol(f"{cur} {i - 1} * " + " ".join(f"{pair[j, i]} +" for j in range(i)) + f" {i} d")
        amo.append(cur)
    keep = [k for k in range(len(on)) if on[k] != leave_out]
    lower = p.pol(" ".join(f"{alo[k]}" + (" +" if n else "") for n, k in enumerate(keep)) + " 2 d")
    upper = p.pol(" ".join(f"{amo[k]}" + (" +" if n else "") for n, k in enumerate(keep)) + " 2 d")
    p.pol(f"{lower} {upper} +")
    p.lines += ["rup >= 1 ;", "output NONE ;", "conclusion UNSAT ;", "end pseudo-Boolean proof ;"]
    with open(path, "w") as f:
        f.write("\n".join(p.lines) + "\n")
    return len(p.lines)


def prove(path, out, veripb, quiet=False):
    """Write the proof for the formula at `path` and a tampered copy to `out`
    and have VeriPB check both.  Returns (the proof was accepted, the
    tampered copy was rejected, balls on the scale in the odd weighing)."""
    pz, opts, _ = o.head(path)
    if not opts.ttf:
        sys.exit("not a forced-row formula")
    odd = o.odd_weighing(pz, range(1, pz.n + 1))
    if not odd:
        sys.exit("no weighing holds an odd number of balls: this argument does not apply")
    w = odd[0]
    on = [b for b in range(pz.n) if pz.vec(b + 1)[w]]
    _, clauses = o.header(path)
    name = os.path.basename(path).rsplit(".cnf", 1)[0]
    good = os.path.join(out, name + ".pbp")
    bad = os.path.join(out, name + ".tampered.pbp")
    lines = write_proof(pz, w, on, clauses, good)
    write_proof(pz, w, on, clauses, bad, tampered=True)
    hole = "one pair with a ball off the scale not ruled out" if len(on) == 1 else "one ball left out of the sums"
    if not quiet:
        print(f"{name}: {pz.n} balls, {pz.w} weighings; weighing {w} holds {len(on)} balls; proof {lines} lines")
    verdicts = []
    for what, proof, want in (("proof", good, True), (f"tampered proof ({hole})", bad, False)):
        r = subprocess.run([veripb, path, proof], capture_output=True, text=True)
        ok = r.returncode == 0 and "s VERIFIED UNSATISFIABLE" in r.stdout
        last = [l for l in (r.stdout + r.stderr).splitlines() if l.strip()][-1:]
        if not quiet:
            print(f"  {what}: {'accepted' if ok else 'rejected'} (wanted {'accepted' if want else 'rejected'}) "
                  f"{'OK' if ok == want else 'MISMATCH'}; last line: {last[0][:140] if last else ''}")
        verdicts.append(ok)
    return verdicts[0], not verdicts[1], len(on)


def selftest(veripb):
    """Toys of tools/oddball_read.py with forced rows and an odd weighing:
    the proof must be accepted and the tampered copy rejected, for three and
    five balls on the scale and for one ball alone on it."""
    import tempfile
    fails = 0
    with tempfile.TemporaryDirectory(prefix="oddball-odd-proof-") as d:
        for n, w, balls in ((6, 3, 3), (8, 3, 5), (2, 3, 1)):
            path = os.path.join(d, f"toy_{n}_{w}_ttf.cnf")
            nvars, cls = o.toy_clauses(n, w, ttf=True)
            o.write_cnf(path, nvars, cls)
            accepted, rejected, on = prove(path, d, veripb, quiet=True)
            ok = accepted and rejected and on == balls
            fails += not ok
            print(f"  {n} balls, {w} weighings, {on} on the scale in the odd weighing (wanted {balls}): "
                  f"proof {'accepted' if accepted else 'REJECTED'}, tampered copy {'rejected' if rejected else 'ACCEPTED'}"
                  f"{'' if ok else '  <-- wrong'}")
    print("selftest:", "FAILED" if fails else "ok")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("file", help='a formula, or the word "selftest"')
    ap.add_argument("--out", default=".")
    ap.add_argument("--veripb", default=DEFAULT_VERIPB)
    a = ap.parse_args()
    if a.file == "selftest":
        sys.exit(selftest(a.veripb))
    accepted, rejected, _ = prove(a.file, a.out, a.veripb)
    sys.exit(0 if accepted and rejected else 1)


if __name__ == "__main__":
    main()
