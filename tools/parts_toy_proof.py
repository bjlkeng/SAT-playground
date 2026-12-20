#!/usr/bin/env python3
"""The parts pass, as a prototype with checked proofs (bead SAT-playground-dhs.1).

A cardinality constraint says "at least `need` of these literals are true".
Some formulas are one such constraint over literals whose other clauses fall
into separate parts: sets of clauses that share no variable. Then each part
can be asked alone "how many of your counted literals can be true at most?",
and when the answers add up to less than `need` the formula has no model.

This tool is the checked reference for the solver's pass (`--structparts`,
`solver/13-kissat-rs/src/structparts.rs`): the same split, the same
questions, the same proof lines, with every proof run through VeriPB. Nothing
here knows what the parts are (graphs, puzzles): it reads clauses.

    python3 tools/parts_toy_proof.py selftest [--solver BIN] [--veripb BIN]
    python3 tools/parts_toy_proof.py file F.cnf[.xz] [--solver BIN] [--limit S] [--no-proof]

The split, for a count over literals whose variables are X:
  1. The variables outside X are grouped into blocks: two of them are in one
     block when they share a clause.
  2. A block that reaches every variable of X through its clauses, and has
     at most |X| * |X| variables, is taken for an encoding of a constraint
     over all of X and is left out (the count's own auxiliary variables, and
     those of its twin "at most"). A larger block cannot be such an encoding
     and stays.
  3. The clauses that are left are grouped by shared variables. A group that
     holds a variable of X is a part.
  4. With fewer than two parts that have clauses, or one part that holds more
     than half of the formula's clauses, it is not the shape.
Leaving clauses out can only make a part's answer larger, so any split is
sound; this one is chosen to find the parts when they are there.

A part's question, for threshold J over its counted literals y_1..y_m: fresh
variables s(i,j) meaning "at least j of y_1..y_i are true", for the j that can
matter, with clauses both ways:

    C1  s(i,j) v -s(i-1,j)                 more literals, still at least j
    C2  s(i,j) v -y_i v -s(i-1,j-1)        one more true literal
    C3  -s(i,j) v s(i-1,j) v y_i           where the j trues are
    C4  -s(i,j) v s(i-1,j-1)

and the unit clause s(m,J). When the part with these clauses has no model, at
most J - 1 of its literals can be true.

The proof (VeriPB 3.0), for a part whose question J = u + 1 has no model:
    D1(i,j)  j ~s + y_1 + ... + y_i >= j              red, witness s -> 0
    D2(i,j)  (i-j+1) s + ~y_1 + ... + ~y_i >= i-j+1   red, witness s -> 1
    C1..C4   each one `pol` line: two definitions added (and a literal
             weakened where one is left over), then a saturation
    unit     pbc "~s(m,J) >= 1": the solver's learned clauses in order,
             each a `rup` line, the last one the empty clause
    bound    pol D2(m,J) + (m-u) * unit:  ~y_1 + ... + ~y_m >= m - u
The bounds of the parts, the count's own constraint and a weakening for each
counted literal outside the bounded parts add up to 0 >= a positive number.

The solver is run with no simplification, so every line of its proof is a
clause that unit propagation gives.
"""
import argparse
import itertools
import lzma
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import card_toy_proof as T  # noqa: E402

SOLVER = ROOT / "solver" / "13-kissat-rs" / "target" / "release" / "sat-solver"
STOCK = ["--structsym=0", "--structparity=0", "--structcount=0", "--structarith=0", "--structsort=0", "--structdiv=0",
         "--structdd=0", "--gauss=0", "--card=0", "--structpoints=0", "--freewalk=0", "--ctlsplit=0",
         "--structarithunfuse=0", "--structkara=0", "--factorsize=5", "--factoreffort=50", "--structpair=0",
         "--carddemand=0", "--structmatch=0", "--structplanes=0", "--structenum=0", "--structenumwide=0",
         "--gausssubsumed=0", "--structparts=0"]
# the helper: no simplification and no variable addition, so every proof line is a clause unit propagation gives
HELPER = STOCK + ["--simplify=0", "--preprocess=0", "--factor=0", "--preprocessfactor=0"]
COUNT = re.compile(r"^c cardread (\w+) n=(\d+) need=(-?\d+) lits=\[(.*)\]$")
MIN_LITS = 8        # a count over fewer literals is not looked at


def lit(l):
    return f"x{l}" if l > 0 else f"~x{-l}"


def read_cnf(path):
    op = lzma.open if str(path).endswith(".xz") else open
    nv, clauses, cur = 0, [], []
    with op(path, "rt", errors="replace") as f:
        for line in f:
            c = line[:1]
            if c == "p":
                nv = int(line.split()[2])
                continue
            if c in ("c", "%", "\n", ""):
                continue
            for t in line.split():
                if t == "0":
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(int(t))
    return nv, clauses


def write_cnf(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


class Find:
    def __init__(self, n):
        self.p = list(range(n + 1))

    def find(self, x):
        p = self.p
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[b] = a


def split(nv, clauses, lits):
    """The parts of the formula under a count over `lits`. Returns (parts, dropped clause count); a part is
    (its counted literals, its clauses), the parts with clauses first, largest first."""
    inx = [False] * (nv + 1)
    for l in lits:
        inx[abs(l)] = True
    n = len(lits)
    blocks = Find(nv)
    for c in clauses:
        first = 0
        for l in c:
            v = abs(l)
            if not inx[v]:
                if first:
                    blocks.union(first, v)
                else:
                    first = v
    touch = {}
    for c in clauses:
        b = 0
        for l in c:
            if not inx[abs(l)]:
                b = blocks.find(abs(l))
                break
        if b:
            s = touch.setdefault(b, set())
            if len(s) < n:
                for l in c:
                    if inx[abs(l)]:
                        s.add(abs(l))
    size = {}
    for v in range(1, nv + 1):
        if not inx[v]:
            b = blocks.find(v)
            size[b] = size.get(b, 0) + 1
    dropped = {b for b, s in touch.items() if len(s) == n and size[b] <= n * n}
    groups = Find(nv)
    kept = []
    for i, c in enumerate(clauses):
        b = 0
        for l in c:
            if not inx[abs(l)]:
                b = blocks.find(abs(l))
                break
        if b in dropped:
            continue
        kept.append(i)
        for l in c[1:]:
            groups.union(abs(c[0]), abs(l))
    by = {}
    for l in lits:
        by.setdefault(groups.find(abs(l)), ([], []))[0].append(l)
    for i in kept:
        if clauses[i]:
            r = groups.find(abs(clauses[i][0]))
            if r in by:
                by[r][1].append(clauses[i])
    parts = sorted(by.values(), key=lambda p: (-(len(p[1]) > 0), -len(p[0]), abs(p[0][0])))
    return parts, len(clauses) - len(kept)


def counter(lits, J, top):
    """The clauses of "s(m,J): at least J of lits", both ways, and the table of the fresh variables (numbered
    from top + 1). The unit clause on s(m,J) is not among them."""
    m = len(lits)
    s = {}
    for i in range(1, m + 1):
        for j in range(max(1, J - (m - i)), min(i, J) + 1):
            top += 1
            s[(i, j)] = top
    cl = []
    for (i, j), v in s.items():
        y = lits[i - 1]
        if (i - 1, j) in s:
            cl.append(("C1", i, j, [v, -s[(i - 1, j)]]))
            cl.append(("C3", i, j, [-v, s[(i - 1, j)], y]))
        else:
            assert j == i
            cl.append(("C3", i, j, [-v, y]))
        if j >= 2:
            cl.append(("C2", i, j, [v, -y, -s[(i - 1, j - 1)]]))
            cl.append(("C4", i, j, [-v, s[(i - 1, j - 1)]]))
        else:
            cl.append(("C2", i, j, [v, -y]))
    return cl, s, top


class Helper:
    """Our solver as the helper: one question a run, on a part renumbered to 1..p."""

    def __init__(self, solver, tmp, limit):
        self.solver, self.tmp, self.limit = str(solver), tmp, limit
        self.runs = 0
        self.seconds = 0.0
        self.conflicts = 0

    def solve(self, nv, clauses, proof):
        self.runs += 1
        cnf = os.path.join(self.tmp, f"q{self.runs}.cnf")
        write_cnf(cnf, nv, clauses)
        cmd = [self.solver, "-q", "--no-binary"] + HELPER + [cnf]
        drat = os.path.join(self.tmp, f"q{self.runs}.drat")
        if proof:
            cmd.append(drat)
        env = {k: v for k, v in os.environ.items() if not k.startswith("SAT_")}
        t0 = time.time()
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=self.limit)
        except subprocess.TimeoutExpired:
            return "limit", None
        self.seconds += time.time() - t0
        out = p.stdout
        if "s SATISFIABLE" in out:
            true = set()
            for line in out.splitlines():
                if line.startswith("v "):
                    true.update(int(t) for t in line.split()[1:] if t != "0")
            for c in clauses:
                if not any(l in true for l in c):
                    raise SystemExit("the helper's model violates a clause")
            return "sat", true
        if "s UNSATISFIABLE" in out:
            lines = []
            if proof:
                with open(drat) as f:
                    for line in f:
                        t = line.split()
                        if t and t[0] != "d":
                            lines.append([int(x) for x in t[:-1]])
            return "unsat", lines
        return "limit", None


def bound_part(helper, lits, clauses, stop_at, proof):
    """The most of `lits` that can be true under `clauses`: (status, low, high, record). `low` is reached by a
    model, `high` is proved; status exact | open | refuted (the clauses alone have no model) | limit. The
    search stops once `low` reaches `stop_at`. The record holds what the proof needs."""
    local = {}
    for c in clauses:
        for l in c:
            local.setdefault(abs(l), len(local) + 1)
    for l in lits:
        local.setdefault(abs(l), len(local) + 1)
    p = len(local)
    back = {v: k for k, v in local.items()}

    def to_local(l):
        return local[abs(l)] if l > 0 else -local[abs(l)]

    lc = [[to_local(l) for l in c] for c in clauses]
    ly = [to_local(l) for l in lits]
    m = len(lits)
    status, got = helper.solve(p, lc, proof)
    if status == "limit":
        return "limit", 0, m, None
    if status == "unsat":
        return "refuted", 0, 0, {"lines": got, "back": back, "aux": {}, "J": 0}
    low = sum(1 for y in ly if y in got)
    while True:
        if low >= stop_at or low == m:
            return ("exact" if low == m else "open"), low, m, None
        J = low + 1
        cl, s, top = counter(ly, J, p)
        status, got = helper.solve(top, lc + [c for _, _, _, c in cl] + [[s[(m, J)]]], proof)
        if status == "limit":
            return "limit", low, m, None
        if status == "unsat":
            return "exact", low, low, {"lines": got, "back": back, "aux": s, "J": J, "p": p}
        new = sum(1 for y in ly if y in got)
        assert new >= J
        low = new


class Pbp:
    """A VeriPB 3.0 proof file; constraint ids from the number of input clauses."""

    def __init__(self, path, n_clauses):
        self.out = open(path, "w")
        self.out.write("pseudo-Boolean proof version 3.0\n")
        self.n = n_clauses
        self.terms = 0

    def line(self, text, ids=1):
        self.out.write(text + "\n")
        self.n += ids
        self.terms += len(text.split())
        return self.n

    def red(self, terms, rhs, var, value):
        text = " ".join(f"{c} {lit(l)}" for c, l in terms)
        return self.line(f"red {text} >= {rhs} : x{var} -> {value} ;")

    def pol(self, expr):
        return self.line(f"pol {expr} ;")

    def rup(self, clause):
        return self.line("rup " + " ".join(f"1 {lit(l)}" for l in clause) + " >= 1 ;")

    def pbc_rup(self, terms, rhs, clauses):
        text = " ".join(f"{c} {lit(l)}" for c, l in terms)
        self.out.write(f"pbc {text} >= {rhs} : subproof\n")
        for c in clauses:
            self.out.write("    rup " + " ".join(f"1 {lit(l)}" for l in c) + " >= 1 ;\n")
            self.terms += len(c) + 1
        self.out.write("qed;\n")
        self.n += 1 + len(clauses) + 1
        return self.n

    def delete(self, ids):
        if ids:
            self.out.write("del id " + " ".join(map(str, ids)) + " ;\n")

    def finish(self, contradiction=None):
        if contradiction is None:
            self.out.write("output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n")
        else:
            self.out.write(f"output NONE ;\nconclusion UNSAT : {contradiction} ;\nend pseudo-Boolean proof ;\n")
        self.out.close()


def prove_bound(pbp, lits, rec, next_var, claim=None):
    """The lines for "at most u of lits" from a part's record: returns (the bound's id, the next free variable).
    `claim` overrides u (a false claim, for the selftest)."""
    back, aux, J = rec["back"], rec["aux"], rec["J"]
    m = len(lits)
    # the helper's fresh variables as proof variables
    var = {}
    for key in sorted(aux):
        next_var += 1
        var[aux[key]] = next_var

    def glob(l):
        v = abs(l)
        g = back[v] if v in back else var[v]
        return g if l > 0 else -g

    S = {key: var[v] for key, v in aux.items()}
    d1, d2, temp = {}, {}, []
    for (i, j) in sorted(S):
        s = S[(i, j)]
        d1[(i, j)] = pbp.red([(j, -s)] + [(1, y) for y in lits[:i]], j, s, 0)
        d2[(i, j)] = pbp.red([(i - j + 1, s)] + [(1, -y) for y in lits[:i]], i - j + 1, s, 1)
        temp += [d1[(i, j)], d2[(i, j)]]
    for (i, j) in sorted(S):
        y = lits[i - 1]
        if (i - 1, j) in S:
            temp.append(pbp.pol(f"{d1[(i - 1, j)]} {d2[(i, j)]} + {lit(y)} + s"))                    # C1
            temp.append(pbp.pol(f"{d1[(i, j)]} {d2[(i - 1, j)]} + s"))                               # C3
        else:
            temp.append(pbp.pol(f"{d1[(i, j)]}" + "".join(f" {lit(-t)} +" for t in lits[:i - 1]) + " s"))   # C3, j = i
        if j >= 2:
            temp.append(pbp.pol(f"{d1[(i - 1, j - 1)]} {d2[(i, j)]} + s"))                           # C2
            temp.append(pbp.pol(f"{d1[(i, j)]} {d2[(i - 1, j - 1)]} + {lit(-y)} + s"))               # C4
        else:
            temp.append(pbp.pol(f"{d2[(i, j)]}" + "".join(f" {lit(t)} +" for t in lits[:i - 1]) + " s"))    # C2, j = 1
    lines = [[glob(l) for l in c] for c in rec["lines"]]
    if not lines or lines[-1]:
        lines.append([])
    top = S[(m, J)]
    unit = pbp.pbc_rup([(1, -top)], 1, lines)
    u = J - 1 if claim is None else claim
    if claim is None:
        bound = pbp.pol(f"{d2[(m, J)]} {unit} {m - J + 1} * +")
    else:
        bound = pbp.line("rup " + " ".join(f"1 {lit(-y)}" for y in lits) + f" >= {m - u} ;")
    pbp.delete(temp + [unit])
    return bound, next_var


def run_veripb(veripb, cnf, pbp, timeout=3600):
    t0 = time.time()
    r = subprocess.run([str(veripb), str(cnf), str(pbp)], capture_output=True, text=True, timeout=timeout)
    return "s VERIFIED" in r.stdout, time.time() - t0, (r.stdout + r.stderr)[-400:]


# ---------------------------------------------------------------------------
# selftest: toys whose count is a sequential counter, with its proof from card_toy_proof
# ---------------------------------------------------------------------------

def toy(groups, need, negate=False, extra=()):
    """Clauses of the groups (each a list of clauses over its own variables), a count "at least `need` of the
    counted literals" written as a sequential counter over their negations, and the counted literals."""
    nv = max(abs(l) for g in groups for c in g["clauses"] for l in c) if any(g["clauses"] for g in groups) else 0
    nv = max([nv] + [abs(l) for g in groups for l in g["lits"]])
    lits = [l for g in groups for l in g["lits"]]
    enc = T.Enc(nv)
    for g in groups:
        enc.c += [list(c) for c in g["clauses"]]
    enc.c += [list(c) for c in extra]
    # at least `need` of lits  =  at most n - need of their negations
    root = T.sinz(enc, [-l for l in lits], len(lits) - need)
    return enc, root, lits


def refute_toy(args, name, groups, need, want, claim_bad=False):
    enc, root, lits = toy(groups, need)
    with tempfile.TemporaryDirectory() as d:
        cnf = os.path.join(d, "f.cnf")
        write_cnf(cnf, enc.nv, enc.c)
        parts, dropped = split(enc.nv, enc.c, lits)
        helper = Helper(args.solver, d, 60)
        pbp_path = os.path.join(d, "f.pbp")
        p = T.Proof(pbp_path, len(enc.c))
        card = T.prove_cap(p, root)          # sum over the leaves of ~leaf >= need, the leaves are ~lits
        p.out.close()
        pbp = Pbp.__new__(Pbp)
        pbp.out = open(pbp_path, "a")
        pbp.n = p.n
        pbp.terms = 0
        next_var = enc.nv
        bounds, total, free = [], 0, []
        verdict = "refuted"
        for plits, pcl in parts:
            if not pcl:
                total += len(plits)
                free += plits
                continue
            status, low, high, rec = bound_part(helper, plits, pcl, len(lits) + 1, True)
            if status == "refuted":
                verdict = "part-refuted"
                for c in rec["lines"]:
                    pbp.rup([rec["back"][abs(l)] * (1 if l > 0 else -1) for l in c])
                last = pbp.rup([])
                pbp.finish(last)
                break
            total += high
            if high < len(plits):
                b, next_var = prove_bound(pbp, plits, rec, next_var, claim=(high - 1 if claim_bad else None))
                bounds.append(b)
            else:
                free += plits
        else:
            if total < need or claim_bad:
                expr = str(card) + "".join(f" {b} +" for b in bounds) + "".join(f" {lit(-y)} +" for y in free)
                pbp.pol(expr)
                last = pbp.rup([])
                pbp.finish(last)
            else:
                verdict = "open"
                pbp.finish()
        ok, secs, tail = run_veripb(args.veripb, cnf, pbp_path)
        got = (verdict, ok)
        good = got == want
        print(f"{'ok  ' if good else 'FAIL'} {name}: parts={len(parts)} dropped={dropped} sum={total} need={need} "
              f"verdict={verdict} veripb={'verified' if ok else 'rejected'}")
        if not good:
            print("     ", tail.replace("\n", " | ")[-300:])
        return good


def triangle(a):
    return {"lits": [a, a + 1, a + 2], "clauses": [[-a, -a - 1], [-a, -a - 2], [-a - 1, -a - 2]]}


def path(a, n):
    return {"lits": list(range(a, a + n)), "clauses": [[-(a + i), -(a + i + 1)] for i in range(n - 1)]}


def selftest(args):
    good = True
    # two triangles, at least 3 of the six: each triangle allows one
    good &= refute_toy(args, "two triangles, at least 3", [triangle(1), triangle(4)], 3, ("refuted", True))
    good &= refute_toy(args, "two triangles, at least 2 (a model exists)", [triangle(1), triangle(4)], 2, ("open", True))
    good &= refute_toy(args, "three triangles and two free literals, at least 6",
                       [triangle(1), triangle(4), triangle(7), {"lits": [10], "clauses": []}, {"lits": [11], "clauses": []}],
                       6, ("refuted", True))
    # paths of 5 and 7 vertices allow 3 and 4: at least 8 of the twelve
    good &= refute_toy(args, "paths of 5 and 7, at least 8", [path(1, 5), path(6, 7)], 8, ("refuted", True))
    good &= refute_toy(args, "paths of 5 and 7, at least 7 (a model exists)", [path(1, 5), path(6, 7)], 7, ("open", True))
    # counted literals of both signs: "at most one false" groups
    neg = {"lits": [-1, -2, -3], "clauses": [[1, 2], [1, 3], [2, 3]]}
    neg2 = {"lits": [-4, -5, -6, -7], "clauses": [[4, 5], [4, 6], [4, 7], [5, 6], [5, 7], [6, 7]]}
    good &= refute_toy(args, "negated counted literals, at least 3 of seven", [neg, neg2], 3, ("refuted", True))
    # a part with a variable of its own that is not counted (8 is true exactly when 1 or 2 is)
    own = {"lits": [1, 2, 3], "clauses": [[-1, 8], [-2, 8], [-8, 1, 2], [-8, -3], [-1, -2]]}
    good &= refute_toy(args, "a part with a variable of its own, at least 3 of six", [own, triangle(4)], 3, ("refuted", True))
    # a part whose clauses have no model at all
    dead = {"lits": [1, 2], "clauses": [[1, 2], [-1, 2], [1, -2], [-1, -2]]}
    good &= refute_toy(args, "a part without a model", [dead, triangle(4)], 1, ("part-refuted", True))
    # a false claim has to be rejected by the checker
    good &= refute_toy(args, "a false bound (one less than the truth) is rejected", [triangle(1), triangle(4)], 2,
                       ("refuted", False), claim_bad=True)
    # the counter's clauses, for every small m and J: exactly the assignments with at least J trues set s(m,J)
    for m in range(1, 7):
        for J in range(1, m + 1):
            ys = list(range(1, m + 1))
            cl, s, top = counter(ys, J, m)
            for bits in itertools.product((False, True), repeat=m):
                val = {i + 1: b for i, b in enumerate(bits)}
                # the fresh variables are forced: propagate the definitions
                for (i, j), v in sorted(s.items()):
                    val[v] = sum(bits[:i]) >= j
                for _, _, _, c in cl:
                    if not any(val[abs(l)] == (l > 0) for l in c):
                        print(f"FAIL counter m={m} J={J}: a clause is false under the meant values")
                        good = False
                if val[s[(m, J)]] != (sum(bits) >= J):
                    good = False
    print("counter clauses hold under the meant values for m <= 6" if good else "FAIL")
    print("selftest passed" if good else "selftest FAILED")
    return 0 if good else 1


# ---------------------------------------------------------------------------
# a real formula
# ---------------------------------------------------------------------------

def hook_counts(solver, cnf):
    env = {k: v for k, v in os.environ.items() if not k.startswith("SAT_")}
    env["SAT_CARD_READ_CHECK"] = "/dev/null"
    p = subprocess.run([str(solver), "-q"] + STOCK + ["--card=1", "--conflicts=0", str(cnf)], capture_output=True,
                       text=True, env=env)
    out = []
    for line in p.stdout.splitlines():
        m = COUNT.match(line)
        if m:
            lits = [int(x) for x in m.group(4).split(",") if x.strip()]
            out.append((m.group(1), int(m.group(3)), lits))
    return out


def on_file(args):
    if "sat-comp-2026" in os.path.realpath(args.file):
        sys.exit("refusing a holdout file")
    with tempfile.TemporaryDirectory() as d:
        cnf = args.file
        if cnf.endswith(".xz"):
            cnf = os.path.join(d, "f.cnf")
            with lzma.open(args.file) as src, open(cnf, "wb") as dst:
                dst.write(src.read())
        counts = [c for c in hook_counts(args.solver, cnf) if c[1] >= 2 and len(c[2]) >= MIN_LITS]
        print(f"counts with need >= 2 over at least {MIN_LITS} literals: {len(counts)}")
        if not counts:
            return 0
        nv, clauses = read_cnf(cnf)
        seen = {}
        for form, need, lits in sorted(counts, key=lambda c: -len(c[2])):
            key = frozenset(abs(l) for l in lits)
            if key not in seen:
                seen[key] = split(nv, clauses, lits)
            parts, dropped = seen[key]
            # the split is by variable; the literals are this count's own
            sign = {abs(l): l for l in lits}
            parts = [([sign[abs(l)] for l in plits], pcl) for plits, pcl in parts]
            real = [p for p in parts if p[1]]
            print(f"count {form}: at least {need} of {len(lits)}; clauses left out {dropped} of {len(clauses)}; "
                  f"parts {len(parts)}, with clauses {len(real)}, largest {[len(p[0]) for p in real[:6]]}")
            if len(real) < 2:
                print("  fewer than two parts with clauses: not the shape")
                continue
            # as the pass (src/structparts.rs, `run`): a part that holds more than half of the formula's
            # clauses is the formula, more or less, and its question would be the formula's own
            if 2 * max(len(p[1]) for p in real) > len(clauses):
                print("  one part holds more than half of the clauses: not the shape")
                continue
            helper = Helper(args.solver, d, args.limit)
            pbp_path = os.path.join(d, "bounds.pbp")
            pbp = Pbp(pbp_path, len(clauses))
            next_var = nv
            total = sum(len(p[0]) for p in parts if not p[1])
            low_total = total
            status = "?"
            for k, (plits, pcl) in enumerate(real):
                t0 = time.time()
                before = helper.runs
                # how much the other parts could still reach decides when this one may stop
                status, low, high, rec = bound_part(helper, plits, pcl, len(plits) + 1, not args.no_proof)
                print(f"  part {k}: literals {len(plits)} clauses {len(pcl)} status {status} at most {high} "
                      f"(a model has {low}) questions {helper.runs - before} seconds {time.time() - t0:.1f}")
                if status == "limit":
                    break
                total += high
                low_total += low
                if rec and status == "exact" and high < len(plits) and not args.no_proof:
                    _, next_var = prove_bound(pbp, plits, rec, next_var)
            pbp.finish()
            if status == "limit":
                print("  a question ran into the time limit: no verdict")
                continue
            print(f"  the parts allow at most {total} (models reach {low_total}); the count needs {need}: "
                  f"{'NO MODEL' if total < need else 'not refuted by the sum'}; helper {helper.seconds:.1f} s in {helper.runs} runs")
            if not args.no_proof:
                ok, secs, tail = run_veripb(args.veripb, cnf, pbp_path)
                print(f"  proof of the parts' bounds: {os.path.getsize(pbp_path) / 1e6:.1f} MB, {pbp.terms} terms, "
                      f"VeriPB {'verified' if ok else 'REJECTED'} in {secs:.1f} s")
                if not ok:
                    print("   ", tail.replace("\n", " | "))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["selftest", "file"])
    ap.add_argument("file", nargs="?")
    ap.add_argument("--solver", default=str(SOLVER))
    ap.add_argument("--veripb", default=str(T.VERIPB))
    ap.add_argument("--limit", type=float, default=600)
    ap.add_argument("--no-proof", action="store_true")
    a = ap.parse_args()
    if a.cmd == "selftest":
        return selftest(a)
    if not a.file:
        ap.error("file needs a formula")
    return on_file(a)


if __name__ == "__main__":
    sys.exit(main())
