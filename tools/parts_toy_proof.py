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

The split bound (`--structpartscut`, bead SAT-playground-d96.48): where the
counted literals lie in one part, the part is cut along breadth-first layers
(`cut_split`, the solver's `cut_part`): two searches over the clause-variable
graph, from the part's first counted variable and from the variable reached
last; a clause spans one layer or two neighbouring ones; the boundary with the
fewest clauses across for the counted literals on its smaller side, among
those with a quarter of them on each side, is taken when at most an eighth of
the part's clauses cross it. The clauses across are left out, which only adds
models. The questions then aim at a refutation (`shares`): need - 1 - free is
shared out by the parts' sizes. Its proof is in two files (`prove_cut`):
    VeriPB   the constraint, each bounded part's counter (D1, D2 and its
             clauses C1..C4, kept for F'), the sum constraint + D2(m,J) of
             every part, and from it the clause s_1 v .. v s_k (kept); the
             output is F' = F + the kept clauses
    DRAT     each part's helper lines and deletions with -s(m,J) added, then
             -s(m,J) alone; then the empty clause
and the gate (tools/proof_gate.py) checks both.

An equal input literal counted in place of an auxiliary literal
(`--structpartsequiv`, bead SAT-playground-d96.94; the solver's `equal_inputs`
and `write_swaps`). A recovered constraint can count a literal l of the
encoding's own where the formula has an input literal x equal to it (in the
1-ZC files the first state of the counter, -s(1,0), stands for the vertex x1).
The split then finds l in no clause of a part, counts it as true, and leaves
x's clauses out with the encoding. With "l implies x" a clause of the formula,
or a chain of two of its two-literal clauses, the constraint over the
exchanged literals is one cutting-planes step away:
    link     rup  ~l + x >= 1                     (unit propagation gives it)
    swap     pol  constraint + link               l + ~l cancels: ... + x >= need
    check    e    sum of the exchanged literals >= need : swap
and everything after it (the split, the questions, the bounds, the sum) is
made over the exchanged literals. For the twin "at least need' of the negated
literals" the link is "x implies l" (~x + l >= 1).
The solver makes the exchange only for a set of counted literals that goes to
the split bound (one part, cut along layers), and the toys of the path below
are that case. The toy of the four edges writes the same three lines before
the bounds of separate parts: the proof is as valid there, and the solver does
not make the exchange there (bead SAT-playground-d96.112).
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
import proof_gate as G  # noqa: E402

SOLVER = ROOT / "solver" / "13-kissat-rs" / "target" / "release" / "sat-solver"
STOCK = ["--structsym=0", "--structparity=0", "--structcount=0", "--structarith=0", "--structsort=0", "--structdiv=0",
         "--structdd=0", "--gauss=0", "--card=0", "--structpoints=0", "--freewalk=0", "--ctlsplit=0",
         "--structarithunfuse=0", "--structkara=0", "--factorsize=5", "--factoreffort=50", "--structpair=0",
         "--carddemand=0", "--structmatch=0", "--structplanes=0", "--structenum=0", "--structenumwide=0",
         "--gausssubsumed=0", "--structparts=0", "--structexcl=0", "--factortwin=0", "--structpartscut=0", "--freewalkswap=0", "--carddemandcover=0", "--structrelax=0", "--structtensor=0", "--structpartsequiv=0", "--freewalkrel=0", "--structdouble=0", "--structmatchtight=0", "--structmatchlift=0", "--structcancel=0", "--structexclclique=0"]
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


CUT_SIDE = 4      # a cut leaves a quarter of the part's counted literals on each side
CUT_SHARE = 8     # and is taken when at most an eighth of the part's clauses cross it
CUT_PART = 4      # after it no part may hold more than a quarter of the formula's clauses


def cut_split(nv, parts):
    """The split bound's cut (the solver's `cut_part`) of the part with the most clauses. `parts` as
    `split` returns them (counted literals, clauses); returns (new parts or None, what was found)."""
    real = [k for k, p in enumerate(parts) if p[1]]
    if not real:
        return None, {"why": "none"}
    k = max(real, key=lambda k: (len(parts[k][1]), -k))
    lits, clauses = parts[k]
    occ = {}
    for ci, c in enumerate(clauses):
        for l in c:
            occ.setdefault(abs(l), []).append(ci)

    def search(start):
        layer, seen, queue, h = {start: 0}, set(), [start], 0
        while h < len(queue):
            v = queue[h]
            h += 1
            for ci in occ.get(v, []):
                if ci in seen:
                    continue
                seen.add(ci)
                for l in clauses[ci]:
                    if abs(l) not in layer:
                        layer[abs(l)] = layer[v] + 1
                        queue.append(abs(l))
        return layer, queue

    m = len(lits)
    least = max(1, -(-m // CUT_SIDE))

    def better(a, small, best):
        return best is None or a * best[2] < best[1] * small or (a * best[2] == best[1] * small and small > best[2])

    def boundary(layer, queue):
        layers = layer[queue[-1]] + 1
        count = [0] * layers
        for l in lits:
            count[layer[abs(l)]] += 1
        across = [0] * layers
        for c in clauses:
            ls = [layer[abs(l)] for l in c]
            assert max(ls) <= min(ls) + 1, "a clause spans more than two layers"
            if max(ls) > min(ls):
                across[min(ls)] += 1
        best, below = None, 0
        for t in range(layers - 1):
            below += count[t]
            small = min(below, m - below)
            if small >= least and better(across[t], small, best):
                best = (t, across[t], small, below)
        return layers, best

    # both searches' layers, the better boundary (the solver's `cut_part`)
    layer1, queue1 = search(abs(lits[0]))
    layers1, best1 = boundary(layer1, queue1)
    layer, queue = search(queue1[-1])
    layers, best = boundary(layer, queue)
    if best1 is not None and better(best1[1], best1[2], best):
        layer, layers, best = layer1, layers1, best1
    info = {"layers": layers}
    if best is None:
        info["why"] = "uneven"
        return None, info
    t, a, _, first = best
    info.update(at=t, across=a, sides=(first, m - first))
    if a * CUT_SHARE > len(clauses):
        info["why"] = "large"
        return None, info
    info["why"] = "taken"

    def crosses(c):
        ls = [layer[abs(l)] for l in c]
        return min(ls) == t and max(ls) == t + 1

    groups = Find(nv)
    for c in clauses:
        if not crosses(c):
            for l in c[1:]:
                groups.union(abs(c[0]), abs(l))
    by = {}
    for l in lits:
        by.setdefault(groups.find(abs(l)), ([], []))[0].append(l)
    for c in clauses:
        if c and not crosses(c):
            r = groups.find(abs(c[0]))
            if r in by:
                by[r][1].append(c)
    fresh = sorted(by.values(), key=lambda p: (-(len(p[1]) > 0), -len(p[0]), abs(p[0][0])))
    return parts[:k] + parts[k + 1:] + fresh, info


def shares(states, cap):
    """The solver's `shares`: states are (m, low, up); the shares of cap, near the parts' sizes."""
    total = max(1, sum(m for m, _, _ in states))

    def at(p):
        v = [min(max(p * m // total, low), up) for m, low, up in states]
        return v, sum(v)

    lo, hi = 0, (cap + 1) * total + 1
    while hi - lo > 1:
        mid = lo + (hi - lo) // 2
        if at(mid)[1] <= cap:
            lo = mid
        else:
            hi = mid
    v, s = at(lo)
    for k, (m, low, up) in enumerate(states):
        if s >= cap:
            break
        if v[k] < up:
            v[k] += 1
            s += 1
    return v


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

    def solve(self, nv, clauses, proof, steps=False):
        """("sat", true literals) | ("unsat", added lines) | ("limit", None); with `steps` the
        lines of an "unsat" come with the deletions, as ("a" | "d", clause)."""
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
                            lines.append(("a", [int(x) for x in t[:-1]]) if steps else [int(x) for x in t[:-1]])
                        elif t and steps:
                            lines.append(("d", [int(x) for x in t[1:-1]]))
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

    def equals(self, lits, need, cid):
        """A check, no derivation: constraint `cid` is exactly "at least `need` of `lits`"."""
        self.out.write("e " + " ".join(f"1 {lit(l)}" for l in lits) + f" >= {need} : {cid} ;\n")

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


def cut_bounds(helper, parts, need):
    """The solver's `solve_cut`, in the direction of "at least need": first models, then questions
    at the shares of need - 1 - free, until the bounds add up to at most that (refuted) or the models
    to more (open). Returns (status, the parts' states); a state's `rec` holds the helper's lines
    with their deletions for its last "no"."""
    free = sum(len(p[0]) for p in parts if not p[1])
    st = []
    for plits, pcl in [p for p in parts if p[1]]:
        local = {}
        for c in pcl:
            for l in c:
                local.setdefault(abs(l), len(local) + 1)
        for l in plits:
            local.setdefault(abs(l), len(local) + 1)

        def to_local(l, local=local):
            return local[abs(l)] if l > 0 else -local[abs(l)]
        lc = [[to_local(l) for l in c] for c in pcl]
        ly = [to_local(l) for l in plits]
        status, got = helper.solve(len(local), lc, True)
        if status != "sat":
            return ("part-refuted" if status == "unsat" else "limit"), None
        st.append({"lits": plits, "ly": ly, "lc": lc, "back": {v: g for g, v in local.items()}, "p": len(local),
                   "low": sum(1 for y in ly if y in got), "up": len(plits), "rec": None})
    cap = need - 1 - free
    if cap < 0:
        return "open", st
    while True:
        if sum(s["up"] for s in st) <= cap:
            return "refuted", st
        if sum(s["low"] for s in st) > cap:
            return "open", st
        v = shares([(len(s["ly"]), s["low"], s["up"]) for s in st], cap)
        # the part with the most room between its share and its best model, of two alike the first
        k = max((k for k in range(len(st)) if v[k] < st[k]["up"]), key=lambda k: (v[k] - st[k]["low"], -k))
        s, J = st[k], v[k] + 1
        cl, sv, top = counter(s["ly"], J, s["p"])
        status, got = helper.solve(top, s["lc"] + [c for *_, c in cl] + [[sv[(len(s["ly"]), J)]]], True, steps=True)
        if status == "limit":
            return "limit", st
        if status == "sat":
            assert sum(1 for y in s["ly"] if y in got) >= J
            s["low"] = sum(1 for y in s["ly"] if y in got)
        else:
            s["up"], s["rec"] = J - 1, {"J": J, "steps": got, "aux": sv, "cl": cl}


def counter_lines(pbp, ys, S):
    """The solver's `write_counter`: D1 and D2 of every counter variable (`red`) and its clauses C1..C4
    (`pol`), kept for F'. Returns the clauses' ids, the clauses, and the D2 ids."""
    d1, d2, ids, clauses = {}, {}, [], []
    for (i, j) in sorted(S):
        sv = S[(i, j)]
        d1[(i, j)] = pbp.red([(j, -sv)] + [(1, y) for y in ys[:i]], j, sv, 0)
        d2[(i, j)] = pbp.red([(i - j + 1, sv)] + [(1, -y) for y in ys[:i]], i - j + 1, sv, 1)
    for (i, j) in sorted(S):
        y, sv = ys[i - 1], S[(i, j)]
        if (i - 1, j) in S:
            ids.append(pbp.pol(f"{d1[(i - 1, j)]} {d2[(i, j)]} + {lit(y)} + s"))
            clauses.append([sv, -S[(i - 1, j)]])
            ids.append(pbp.pol(f"{d1[(i, j)]} {d2[(i - 1, j)]} + s"))
            clauses.append([-sv, S[(i - 1, j)], y])
        else:
            ids.append(pbp.pol(f"{d1[(i, j)]}" + "".join(f" {lit(-t)} +" for t in ys[:i - 1]) + " s"))
            clauses.append([-sv, y])
        if j >= 2:
            ids.append(pbp.pol(f"{d1[(i - 1, j - 1)]} {d2[(i, j)]} + s"))
            clauses.append([sv, -y, -S[(i - 1, j - 1)]])
            ids.append(pbp.pol(f"{d1[(i, j)]} {d2[(i - 1, j - 1)]} + {lit(-y)} + s"))
            clauses.append([-sv, S[(i - 1, j - 1)]])
        else:
            ids.append(pbp.pol(f"{d2[(i, j)]}" + "".join(f" {lit(t)} +" for t in ys[:i - 1]) + " s"))
            clauses.append([sv, -y])
    return ids, clauses, d2


def prove_cut(pbp, card, st, free, next_var, drat_path, tamper=None):
    """The two files of a refutation after a cut (module text): the VeriPB lines go to `pbp` (its
    output section is the caller's), the DRAT lines to `drat_path`. Returns (kept ids, kept clauses,
    next free variable). `tamper` "lift": the first part's lines get the second part's literal."""
    keep_ids, keep_clauses, tops, lifted = [], [], [], []
    expr = f"{card}"
    for s in st:
        lits = s["lits"]
        if s["rec"] is None:
            expr += "".join(f" {lit(-y)} +" for y in lits)
            continue
        rec = s["rec"]
        m, J, aux = len(lits), rec["J"], rec["aux"]
        var = {}
        for key in sorted(aux):
            next_var += 1
            var[aux[key]] = next_var
        S = {key: var[v] for key, v in aux.items()}
        ids, clauses, d2 = counter_lines(pbp, lits, S)
        keep_ids += ids
        keep_clauses += clauses
        expr += f" {d2[(m, J)]} +"
        tops.append(S[(m, J)])
        lifted.append((s, var, aux[(m, J)], S[(m, J)]))
    expr += "".join(f" {lit(-y)} +" for y in free)
    pbp.pol(expr)
    keep_ids.append(pbp.rup(tops))
    keep_clauses.append(list(tops))
    with open(drat_path, "w") as f:
        for k, (s, var, htop, top) in enumerate(lifted):
            unit = -tops[1] if (tamper == "lift" and k == 0 and len(tops) > 1) else -top
            inputs = {tuple(sorted(c)) for c in s["lc"] + [c for *_, c in s["rec"]["cl"]] + [[htop]]}

            def glob(l, back=s["back"], var=var):
                g = back[abs(l)] if abs(l) in back else var[abs(l)]
                return g if l > 0 else -g
            for kind, c in s["rec"]["steps"]:
                if (kind == "a" and not c) or htop in c:
                    continue
                holds = -htop in c
                if kind == "d" and not holds and tuple(sorted(c)) in inputs:
                    continue
                g = [glob(l) for l in c] + ([] if holds else [unit])
                f.write(("d " if kind == "d" else "") + " ".join(map(str, g)) + " 0\n")
            f.write(f"{unit} 0\n")
        f.write("0\n")
    return keep_ids, keep_clauses, next_var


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
    nv = max([nv] + [abs(l) for g in groups for l in g["lits"]] + [abs(l) for c in extra for l in c])
    lits = [l for g in groups for l in g["lits"]]
    enc = T.Enc(nv)
    for g in groups:
        enc.c += [list(c) for c in g["clauses"]]
    enc.c += [list(c) for c in extra]
    # at least `need` of lits  =  at most n - need of their negations
    root = T.sinz(enc, [-l for l in lits], len(lits) - need)
    return enc, root, lits


def exchanged(lits, swap):
    """The counted literals with every pair (l, x) of `swap` exchanged, each in l's place."""
    to = dict(swap)
    return [to.get(l, l) for l in lits]


def prove_swap(pbp, card, lits, need, swap):
    """The solver's `write_swaps`: for every pair (l, x) the clause "l implies x" by `rup`, the
    constraint and the links added up in one `pol` line, and the check that the result is "at
    least `need` of the exchanged literals". Returns the id of that constraint."""
    if not swap:
        return card
    links = [pbp.rup([-l, x]) for l, x in swap]
    cid = pbp.pol(str(card) + "".join(f" {k} +" for k in links))
    pbp.equals(exchanged(lits, swap), need, cid)
    return cid


def refute_toy(args, name, groups, need, want, claim_bad=False, extra=(), swap=()):
    enc, root, lits0 = toy(groups, need, extra=extra)
    lits = exchanged(lits0, swap)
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
        card = prove_swap(pbp, card, lits0, need, swap)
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


def cut_toy(args, name, groups, need, want, tamper=None, ask=None, extra=(), swap=()):
    """A toy whose counted literals lie in one part: the split bound's cut, its questions and its
    two-file proof through the gate. `ask` puts the questions for another need (a false proof
    for the selftest: with `ask` above `need` the bounds do not refute the formula). `swap`:
    pairs (l, x), a counted literal l and the input literal x counted in its place (module text)."""
    enc, root, lits0 = toy(groups, need, extra=extra)
    lits = exchanged(lits0, swap)
    with tempfile.TemporaryDirectory() as d:
        cnf = os.path.join(d, "f.cnf")
        write_cnf(cnf, enc.nv, enc.c)
        parts, _ = split(enc.nv, enc.c, lits)
        cut, info = cut_split(enc.nv, parts)
        if cut is not None and (sum(1 for p in cut if p[1]) < 2 or CUT_PART * max(len(p[1]) for p in cut) > len(enc.c)):
            cut, info["why"] = None, "unshaped"
        verdict, gate = info["why"], "-"
        if cut is not None:
            helper = Helper(args.solver, d, 60)
            status, st = cut_bounds(helper, cut, ask or need)
            verdict = status
            if status == "refuted":
                drat = os.path.join(d, "proof")
                p = T.Proof(drat + ".pbp", len(enc.c))
                card = T.prove_cap(p, root)
                p.out.close()
                pbp = Pbp.__new__(Pbp)
                pbp.out = open(drat + ".pbp", "a")
                pbp.n = p.n
                pbp.terms = 0
                card = prove_swap(pbp, card, lits0, need, swap)
                free = [l for plits, pcl in cut if not pcl for l in plits]
                ids, kept, top = prove_cut(pbp, card, st, free, enc.nv, drat, tamper)
                pbp.out.write("core id " + " ".join(map(str, ids)) + " ;\n")
                pbp.out.write("output EQUISATISFIABLE FILE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n")
                pbp.out.close()
                write_cnf(drat + ".derived.cnf", top, kept)
                # the checker named on the command line, not the one the gate would find itself
                G.find_veripb = lambda: str(args.veripb)
                gate = G.check_unsat(cnf, drat, 600)
        # (the gate's verdict is compared by its start: a rejection names the checker, then why)
        good = verdict == want[0] and gate.startswith(want[1])
        print(f"{'ok  ' if good else 'FAIL'} {name}: cut {info} verdict={verdict} gate={gate[:90]}")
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
    # the split bound: one path, cut in the middle; each half of 8 allows 4
    good &= cut_toy(args, "the split bound: a path of 16, at least 9", [path(1, 16)], 9, ("refuted", "ok"))
    good &= cut_toy(args, "the split bound: a path of 24, at least 13", [path(1, 24)], 13, ("refuted", "ok"))
    good &= cut_toy(args, "the split bound: a path of 16, at least 8 (a model exists)", [path(1, 16)], 8, ("open", "-"))
    good &= cut_toy(args, "the split bound: a path of 8 (one clause across of seven is too many)", [path(1, 8)], 5, ("large", "-"))
    # false proofs have to be rejected: the halves' lines with the other half's literal (drat-trim), and
    # the bounds of "at least 9" written for "at least 8", which the halves can meet (VeriPB)
    good &= cut_toy(args, "the split bound: lines given the wrong literal are rejected", [path(1, 16)], 9,
                    ("refuted", "FAIL:drat-trim"), tamper="lift")
    good &= cut_toy(args, "the split bound: bounds of 'at least 9' written for 'at least 8' are rejected", [path(1, 16)], 8,
                    ("refuted", "FAIL:VeriPB"), ask=9)
    # an equal input literal counted in place of an auxiliary literal (module text): the path 1..16
    # whose first vertex the constraint counts through -17 (x17 is "x1 is false", x18 "x1 is true",
    # as the first two states of the 1-ZC files' counter). Counted as it stands, -17 is in no edge
    # clause; with x1 in its place the path of 16 is cut in the middle and each half allows 4
    alias = [[1, 17], [-1, 18], [17, 18], [-17, -18]]
    first = {"lits": list(range(2, 17)) + [-17], "clauses": [[-v, -v - 1] for v in range(2, 16)]}
    good &= cut_toy(args, "an equal input literal: a path of 16 counted through -x17, at least 9", [first], 9,
                    ("refuted", "ok"), extra=[[-1, -2]] + alias, swap=[(-17, 1)])
    good &= cut_toy(args, "an equal input literal: the same path, at least 8 (a model exists)", [first], 8,
                    ("open", "-"), extra=[[-1, -2]] + alias, swap=[(-17, 1)])
    # separate parts: four edges, the fourth one's first vertex (x7) counted through -9
    edges = [{"lits": [a, a + 1], "clauses": [[-a, -a - 1]]} for a in (1, 3, 5)]
    last = {"lits": [-9, 8], "clauses": []}
    alias7 = [[7, 9], [-7, 10], [9, 10], [-9, -10]]
    good &= refute_toy(args, "an equal input literal: four edges, one vertex counted through -x9, at least 5",
                       edges + [last], 5, ("refuted", True), extra=[[-7, -8]] + alias7, swap=[(-9, 7)])
    # a false exchange has to be rejected: without the clause (x1 or x17), -x17 does not imply x1,
    # and the formula has a model (x17 false, x1 false, eight of the path 2..16)
    good &= cut_toy(args, "an equal input literal: a literal that is not implied is rejected", [first], 9,
                    ("refuted", "FAIL:VeriPB"), extra=[[-1, -2]] + alias[1:], swap=[(-17, 1)])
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
