#!/usr/bin/env python3
"""Rows of relaxed constraints under a budget: the argument as a prototype with checked proofs
(beads SAT-playground-d96.76 and d96.77).

This tool is the checked reference for the solver's pass (`--structrelax`,
`solver/13-kissat-rs/src/structrelax.rs`): the same reading, the same checks by unit propagation,
the same proof lines, every proof run through VeriPB. Nothing here knows what the formula is about
(a sports schedule, breaks): it reads clauses. No solver is run: the whole argument is unit
propagation and adding up.

    python3 tools/relax_toy_proof.py selftest [--veripb BIN]
    python3 tools/relax_toy_proof.py file F.cnf[.xz] [--veripb BIN] [--keep DIR] [--no-proof]

What is read, in the order it is read:

  1. Relaxation literals. A literal b is one when the clauses of three literals that hold b are
     exactly two, (b v x v y) and (b v -x v -y): "x and y differ, or b". (Other clauses may hold
     b; the reading does not need b to be pure.)
  2. A budget. For a unit clause (-o): the Horn cone of o. The rules of a head h are all the
     clauses that hold h; the other literals of such a clause, negated, are the rule's
     antecedents ("a and c give h"). An antecedent is a relaxation literal (an input) or a head
     with rules of its own. No cycle. Such a cone computes a monotone function of its inputs, and
     the unit says that the function is false.
  3. The cone as a tree of mergers. The input set of every head; the distinct input sets ordered
     by inclusion have to form a tree (two sets are nested or share nothing). A node's parts are
     the nodes just below it and the inputs of its own. Its outputs are the heads that a rule of
     a larger node reads, and the cone's head o at the root.
  4. For every output h of a node S, the least count t with: "t inputs of S true" gives h by
     forward chaining through the node's own rules, for every way the t can be shared between
     the node's two parts (a part with p true inputs has every output true whose own count is at
     most p: that is the part's lemma). This is an exact check, case by case, by unit propagation.
     A node of three to six single inputs is checked on every set of t inputs.
     The root output's count m gives the budget: at most m - 1 inputs are true.
  5. Chains. The relaxation literals of the budget join their pairs (x, y) into paths of
     variables. A row is a segment of a path; the splits tried are the equal ones (the whole
     path, halves, thirds, quarters).
  6. Pattern variables. For a row with first variable v and relaxation literals b_1..b_q inside:
     zH <-> v and no b_i, zA <-> -v and no b_i. So (zH v zA v b_1 v .. v b_q) holds.
  7. Exclusions. Two pattern variables of different rows exclude each other when setting both
     true gives a conflict by unit propagation. The pattern variables are covered by sets whose
     members exclude each other two by two (greedy). With R rows and c sets, at least L = R - c
     of the rows' relaxation literals are true.
  8. L > budget: no model. L = budget: every relaxation literal of the budget outside the rows is
     false, a row has at most one true relaxation literal, and every set has a true pattern
     variable. L < budget: nothing.

The proof (VeriPB 3.0); t(S,j) is a fresh variable for "at least j inputs of node S are true":

    pattern     (|B|+1) ~z + v + sum ~b >= |B|+1      red, witness z -> 0
                z + ~v + sum b >= 1                    red, witness z -> 1
    row         zH + zA + sum b >= 1                   rup
    exclusion   ~z + ~z' >= 1                          rup
    set         sum over the set of ~z >= size - 1     pol: the pairs, one member at a time
    lower       sum of the rows' b >= R - c            pol: rows + sets
    D1(S,j)     j ~t + sum of S >= j                   red, witness t -> 0
    D2(S,j)     (|S|-j+1) t + sum of ~S >= |S|-j+1     red, witness t -> 1
    sorted      ~t(S,j+1) + t(S,j) >= 1                pol D1(S,j+1) + D2(S,j)
    split       ~t(S,j) + t(A,x) + t(B,y) >= 1         pol D1(S,j) + D2(A,x) + D2(B,y), x + y = j + 1
                (a part with no t at that count: its inputs weakened away instead)
    case        ~t(S,j) + h + ~t(A,p) >= 1             rup, from the largest p down
    lemma       ~t(S,j) + h >= 1                       rup
    (a node of single inputs: clauses over a prefix of its inputs instead of the cases)
    budget      ~t(root,m) >= 1                        rup (the lemma and the unit clause)
                sum of ~S >= |S| - m + 1               pol D2(root,m) + (|S|-m+1) * that
    refutation  pol lower + budget, the inputs outside the rows weakened away: 0 >= L - budget
"""
import argparse
import itertools
import lzma
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VERIPB = ROOT / "tools" / "checkers" / "VeriPB" / "target" / "release" / "veripb"

SPLITS = (1, 2, 3, 4)       # equal splits of a chain that are tried
LEAF_NODE = 6               # a node of more single inputs than this is not read
MIN_ROWS = 2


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


# ---------------------------------------------------------------------------
# unit propagation, with counters: small and plain on purpose
# ---------------------------------------------------------------------------

class Prop:
    def __init__(self, nv, clauses):
        self.cl = []
        for c in clauses:
            d = list(dict.fromkeys(c))
            if any(-l in d for l in d):
                continue                    # a clause with x and -x says nothing
            self.cl.append(d)
        self.occ = defaultdict(list)
        for i, c in enumerate(self.cl):
            for l in c:
                self.occ[l].append(i)
        self.nf = [0] * len(self.cl)
        self.val = [0] * (nv + 1)
        self.trail = []
        self.done = 0
        self.ok = True
        for c in self.cl:
            if len(c) == 0:
                self.ok = False
            elif len(c) == 1 and self.ok:
                self.ok = self.set(c[0])
        if self.ok:
            self.ok = self.run()
        self.root = len(self.trail)

    def value(self, l):
        v = self.val[abs(l)]
        return v if l > 0 else -v

    def set(self, l):
        v = self.value(l)
        if v:
            return v > 0
        self.val[abs(l)] = 1 if l > 0 else -1
        self.trail.append(l)
        return True

    def run(self):
        while self.done < len(self.trail):
            l = self.trail[self.done]
            self.done += 1
            hit = self.occ.get(-l, ())
            for i in hit:
                self.nf[i] += 1
            for i in hit:
                c = self.cl[i]
                if self.nf[i] >= len(c) - 1:
                    open_ = [x for x in c if self.value(x) >= 0]
                    if not open_:
                        return False
                    if len(open_) == 1 and not self.set(open_[0]):
                        return False
        return True

    def back(self, size):
        while len(self.trail) > size:
            l = self.trail.pop()
            if len(self.trail) < self.done:
                for i in self.occ.get(-l, ()):
                    self.nf[i] -= 1
            self.val[abs(l)] = 0
        self.done = min(self.done, size)

    def assume(self, lits):
        """Set the literals and propagate. False on a conflict (the caller takes it back)."""
        for l in lits:
            if not self.set(l):
                return False
        return self.run()


# ---------------------------------------------------------------------------
# the reading
# ---------------------------------------------------------------------------

def relaxation(clauses):
    """literal b -> (x, y) with the clauses (b x y) and (b -x -y), and no other clause of three
    literals that holds b."""
    tern = defaultdict(list)
    for i, c in enumerate(clauses):
        if len(c) == 3 and len({abs(l) for l in c}) == 3:
            for l in c:
                tern[l].append(i)
        elif len(c) == 3:
            for l in set(c):
                tern[l].append(-1)          # a repeated variable: no relaxation literal here
    R = {}
    for b, lst in tern.items():
        if len(lst) != 2 or -1 in lst:
            continue
        c1 = [l for l in clauses[lst[0]] if l != b]
        c2 = [l for l in clauses[lst[1]] if l != b]
        if sorted(c1) == sorted(-l for l in c2):
            R[b] = tuple(c1)
    return R


class Budget:
    """The cone of one unit clause, as a tree of mergers. `why` is set when it is not one."""

    def __init__(self, clauses, occ, R, unit_index):
        self.why = ""
        self.unit = unit_index                  # clause index of the unit (-o)
        self.o = o = -clauses[unit_index][0]
        rules, order, state = {}, [], {}
        stack = [o]
        while stack:
            v = stack[-1]
            st = state.get(v)
            if st == 2:
                stack.pop()
                continue
            if st is None:
                state[v] = 1
                rs = []
                for i in occ.get(v, ()):
                    c = clauses[i]
                    if len(set(c)) != len(c) or any(-l in c for l in c):
                        self.why = "a rule with a repeated variable"
                        return
                    rs.append([-l for l in c if l != v])
                if not rs or any(not a for a in rs):
                    self.why = "a head with no rule" if not rs else "a head that is a unit clause"
                    return
                rules[v] = rs
                for ants in rs:
                    for a in ants:
                        if a in R:
                            continue
                        if state.get(a) == 1:
                            self.why = "cycle"
                            return
                        if a not in state:
                            stack.append(a)
            else:
                state[v] = 2
                order.append(v)
                stack.pop()
        self.rules, self.order = rules, order
        inputs = sorted({a for h in order for ants in rules[h] for a in ants if a in R}, key=lambda l: (abs(l), l < 0))
        if any(-b in inputs for b in inputs):
            self.why = "an input and its negation"
            return
        self.inputs = inputs
        bit = {b: 1 << i for i, b in enumerate(inputs)}
        self.bit = bit
        sup = {}
        for h in order:
            s = 0
            for ants in rules[h]:
                for a in ants:
                    s |= bit[a] if a in R else sup[a]
            sup[h] = s
        self.sup = sup
        size = self.size
        nodes = sorted(set(sup.values()), key=lambda s: (size(s), s))
        roots, kids = [], {}
        for s in nodes:
            mine, rest = [], []
            for r in roots:
                if r & s == r:
                    mine.append(r)
                elif r & s:
                    self.why = "input sets that overlap"
                    return
                else:
                    rest.append(r)
            kids[s] = mine
            roots = rest + [s]
        self.nodes = nodes
        heads_of = defaultdict(list)
        for h in order:
            heads_of[sup[h]].append(h)
        self.heads_of = heads_of
        outputs = defaultdict(list)
        seen = set()
        for h in order:
            for ants in rules[h]:
                for a in ants:
                    if a not in R and sup[a] != sup[h] and a not in seen:
                        seen.add(a)
                        outputs[sup[a]].append(a)
        if o not in seen:
            outputs[sup[o]].append(o)
        pos = {h: i for i, h in enumerate(order)}
        for s in outputs:
            outputs[s].sort(key=lambda h: pos[h])
        self.outputs = outputs
        # the parts of every node: (set, None) a node below, (bit, literal) a single input
        self.parts = {}
        self.thr = {}
        self.cases = 0
        for s in nodes:
            covered = 0
            for k in kids[s]:
                covered |= k
            parts = [(k, None) for k in kids[s]] + [(bit[b], b) for b in inputs if bit[b] & s and not bit[b] & covered]
            self.parts[s] = parts
            kidset = {k for k in kids[s]}
            local = set(heads_of[s])
            for h in heads_of[s]:
                for ants in rules[h]:
                    for a in ants:
                        if a not in R and a not in local and sup[a] not in kidset:
                            self.why = "a rule that reads past the node below"
                            return
            if len(parts) == 2:
                A, B = parts
                ca, cb = size(A[0]), size(B[0])
                for h in outputs[s]:
                    for cand in range(1, size(s) + 1):
                        if all(h in self.derive(s, self.given(A, p) | self.given(B, cand - p))
                               for p in range(max(0, cand - cb), min(cand, ca) + 1)):
                            self.thr[h] = cand
                            break
            elif all(x is not None for _, x in parts) and len(parts) <= LEAF_NODE:
                leaves = [x for _, x in parts]
                for h in outputs[s]:
                    for cand in range(1, len(leaves) + 1):
                        if all(h in self.derive(s, set(c)) for c in itertools.combinations(leaves, cand)):
                            self.thr[h] = cand
                            break
            else:
                n_nodes = sum(1 for _, x in parts if x is None)
                self.why = f"a node with {n_nodes} nodes below it and {len(parts) - n_nodes} inputs of its own"
                return
        if o not in self.thr:
            self.why = "the head is never forced"
            return
        self.root = sup[o]
        self.m = self.thr[o]

    @staticmethod
    def size(s):
        return bin(s).count("1")

    def lits_of(self, s):
        return [b for b in self.inputs if self.bit[b] & s]

    def derive(self, s, true_set):
        """Forward chaining through the rules of node s alone."""
        val = set(true_set)
        for h in self.heads_of[s]:
            if any(all(a in val for a in ants) for ants in self.rules[h]):
                val.add(h)
        return val

    def given(self, part, p):
        """What a part with p true inputs is known to have true: its outputs of count <= p."""
        s, leaf = part
        if leaf is not None:
            return {leaf} if p >= 1 else set()
        return {a for a in self.outputs[s] if self.thr.get(a, 1 << 60) <= p}


def chains_of(R, inputs):
    """Paths of variables joined by the relaxation literals `inputs`: lists of (variables, edges),
    edges[i] the relaxation literal between variables[i] and variables[i + 1]."""
    adj = defaultdict(list)
    for b in inputs:
        x, y = R[b]
        adj[abs(x)].append((abs(y), b))
        adj[abs(y)].append((abs(x), b))
    seen, out = set(), []
    for v in sorted(adj):
        if v in seen or len(adj[v]) != 1:
            continue
        vs, es, prev, cur = [v], [], None, v
        ok = True
        while True:
            seen.add(cur)
            nxt = [(w, b) for w, b in adj[cur] if b != prev]
            if len(adj[cur]) > 2:
                ok = False
            if not nxt or len(adj[cur]) > 2:
                break
            w, b = nxt[0]
            if w in seen:
                ok = False
                break
            vs.append(w)
            es.append(b)
            prev, cur = b, w
        if ok and len(vs) >= 2:
            out.append((vs, es))
    return out


def rows_of(chains, p):
    """The rows of the split into p equal segments: (first variable, relaxation literals inside)."""
    rows = []
    for vs, es in chains:
        n = len(vs)
        if n % p or n // p < 2:
            continue
        q = n // p
        for i in range(p):
            rows.append((vs[i * q], es[i * q:(i + 1) * q - 1]))
    return rows


def pattern_lits(row, home):
    v, bs = row
    return [v if home else -v] + [-b for b in bs]


def exclusions(prop, rows):
    """For the patterns 2r (zH of row r) and 2r + 1 (zA): which exclude each other, by propagation."""
    n = 2 * len(rows)
    adj = [set() for _ in range(n)]
    failed = [False] * n
    base = len(prop.trail)
    pats = [pattern_lits(rows[a // 2], a % 2 == 0) for a in range(n)]
    for a in range(n):
        if not prop.assume(pats[a]):
            failed[a] = True
            prop.back(base)
            continue
        mark = len(prop.trail)
        for b in range(a + 1, n):
            if b // 2 == a // 2:
                continue
            hit = not prop.assume(pats[b])
            prop.back(mark)
            if hit:
                adj[a].add(b)
                adj[b].add(a)
        prop.back(base)
    for a in range(n):
        twin = a ^ 1
        adj[a].add(twin)
        if failed[a]:
            for b in range(n):
                if b != a:
                    adj[a].add(b)
                    adj[b].add(a)
    return adj, failed


def cover(adj):
    """Sets of patterns that exclude each other two by two, every pattern in one set (greedy)."""
    n = len(adj)
    free = set(range(n))
    sets = []
    while free:
        v = max(free, key=lambda x: (len(adj[x] & free), -x))
        clique = [v]
        cand = adj[v] & free
        while cand:
            w = max(cand, key=lambda x: (len(adj[x] & cand), -x))
            clique.append(w)
            cand = cand & adj[w]
        for x in clique:
            free.discard(x)
        sets.append(sorted(clique))
    return sets


class Reading:
    def __init__(self, nv, clauses):
        self.nv, self.clauses = nv, clauses
        self.status, self.why = "none", ""
        self.budget = None
        units = [i for i, c in enumerate(clauses) if len(c) == 1]
        if not units:
            self.why = "no unit clause"
            return
        R = relaxation(clauses)
        self.R = R
        if len(R) < 2:
            self.why = "fewer than two relaxation literals"
            return
        occ = defaultdict(list)
        for i, c in enumerate(clauses):
            for l in set(c):
                occ[l].append(i)
        whys = []
        for u in units:
            b = Budget(clauses, occ, R, u)
            if not b.why:
                self.budget = b
                break
            whys.append(b.why)
        if self.budget is None:
            self.why = "no budget: " + (whys[0] if whys else "")
            return
        b = self.budget
        self.k = b.m - 1
        self.S = b.lits_of(b.root)
        chains = chains_of(R, self.S)
        self.chains = chains
        best = None
        self.tried = []
        prop = None
        for p in SPLITS:
            rows = rows_of(chains, p)
            if len(rows) < MIN_ROWS:
                continue
            if len(rows) <= self.k:
                # L is below the number of rows: this split cannot reach the budget
                self.tried.append((p, len(rows), None, None))
                continue
            if prop is None:
                prop = Prop(nv, clauses)
                if not prop.ok:
                    self.why = "the unit clauses give a conflict"
                    return
            adj, failed = exclusions(prop, rows)
            sets = cover(adj)
            if len(sets) > len(rows):
                # more sets than rows: rows less sets is below zero, and the sum of the
                # rows and the sets gives no bound to compare the budget with
                self.tried.append((p, len(rows), len(sets), None))
                continue
            L = len(rows) - len(sets)
            self.tried.append((p, len(rows), len(sets), L))
            if best is None or L > best[0]:
                best = (L, p, rows, sets, adj)
        if best is None:
            self.status = "loose" if self.tried else "none"
            if any(sets is not None for _, _, sets, _ in self.tried):
                self.why = "a cover of more sets than rows: no bound"
            else:
                self.why = "no split with more rows than the budget" if self.tried else "no rows"
            return
        self.L, self.p, self.rows, self.sets, self.adj = best
        self.status = "refuted" if self.L > self.k else "tight" if self.L == self.k else "loose"


# ---------------------------------------------------------------------------
# the proof
# ---------------------------------------------------------------------------

class Pbp:
    """A VeriPB 3.0 proof file; constraint ids from the number of input clauses."""

    def __init__(self, path, n_clauses):
        self.out = open(path, "w")
        self.out.write("pseudo-Boolean proof version 3.0\n")
        self.n = n_clauses
        self.lines = 0
        self.terms = 0

    def line(self, text):
        self.out.write(text + "\n")
        self.n += 1
        self.lines += 1
        self.terms += len(text.split())
        return self.n

    def red(self, terms, rhs, var, value):
        text = " ".join(f"{c} {lit(l)}" for c, l in terms)
        return self.line(f"red {text} >= {rhs} : x{var} -> {value} ;")

    def pol(self, expr):
        return self.line(f"pol {expr} ;")

    def rup(self, clause):
        return self.line("rup " + " ".join(f"1 {lit(l)}" for l in clause) + " >= 1 ;")

    def finish(self, contradiction=None):
        if contradiction is None:
            self.out.write("output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n")
        else:
            self.out.write(f"output NONE ;\nconclusion UNSAT : {contradiction} ;\nend pseudo-Boolean proof ;\n")
        self.out.close()


def prove_lower(p, rd, next_var, tamper=None):
    """Pattern variables, rows, exclusions, sets and the lower bound. Returns (id of
    "sum of the rows' relaxation literals >= R - c", pattern variables, row ids, set ids, next_var)."""
    rows, sets = rd.rows, rd.sets
    z = []
    d2 = []
    for (v, bs) in rows:
        for home in (True, False):
            next_var += 1
            zv = next_var
            first = v if home else -v
            terms = [(len(bs) + 1, -zv), (1, first)] + [(1, -b) for b in bs]
            p.red(terms, len(bs) + 1, zv, 0)
            d2.append(p.red([(1, zv), (1, -first)] + [(1, b) for b in bs], 1, zv, 1))
            z.append(zv)
    row_ids = []
    for r, (v, bs) in enumerate(rows):
        if tamper == "row" and r == 0:
            row_ids.append(p.rup([z[2 * r]] + list(bs)))         # false: zA left out
        else:
            row_ids.append(p.rup([z[2 * r], z[2 * r + 1]] + list(bs)))
    set_ids = []
    for q in sets:
        if len(q) == 1:
            set_ids.append(None)
            continue
        pair = {}
        for i in range(len(q)):
            for j in range(i):
                pair[(j, i)] = p.rup([-z[q[j]], -z[q[i]]])
        amo = pair[(0, 1)]
        for i in range(2, len(q)):
            # at most one of the first i members, times i - 1, plus the i pairs with the next one,
            # divided by i: at most one of the first i + 1
            expr = f"{amo} {i - 1} *"
            for j in range(i):
                expr += f" {pair[(j, i)]} +"
            amo = p.pol(expr + f" {i} d")
        set_ids.append(amo)
    expr = " ".join(str(i) for i in row_ids) + " +" * (len(row_ids) - 1)
    for q, sid in zip(sets, set_ids):
        if sid is None:
            expr += f" {lit(-z[q[0]])} +"      # a set of one: its pattern weakened away
        else:
            expr += f" {sid} +"
    lower = p.pol(expr)
    return lower, z, row_ids, set_ids, next_var


def prove_budget(p, b, next_var, claim=None):
    """The lemma of every output, node by node, then "at most m - 1 inputs". Returns (id, next_var).
    `claim`: a false count for the root output, for the selftest."""
    size = b.size
    m = b.m if claim is None else claim
    t, d1, d2 = {}, {}, {}

    def tl(s, j):
        return t[(s, j)]

    for s in b.nodes:
        ls = b.lits_of(s)
        n = len(ls)
        top = min(n, max(m, b.m))
        if n == 1:
            t[(s, 1)] = ls[0]
        else:
            for j in range(1, top + 1):
                next_var += 1
                t[(s, j)] = next_var
                d1[(s, j)] = p.red([(j, -next_var)] + [(1, l) for l in ls], j, next_var, 0)
                d2[(s, j)] = p.red([(n - j + 1, next_var)] + [(1, -l) for l in ls], n - j + 1, next_var, 1)
            for j in range(1, top):
                p.pol(f"{d1[(s, j + 1)]} {d2[(s, j)]} + s")
    for part_bit, leaf in {(bit, l) for s in b.nodes for bit, l in b.parts[s] if l is not None}:
        t.setdefault((part_bit, 1), leaf)
    for s in b.nodes:
        parts = b.parts[s]
        n = size(s)
        if n == 1:
            # a node of one input: its outputs are that input's own rules
            for h in b.outputs[s]:
                if h in b.thr:
                    p.rup([-b.lits_of(s)[0], h])
            continue
        # (an output whose count is above the root's is used by no lemma, and the variables
        # t(S, j) are made up to the root's count only)
        outs = [h for h in b.outputs[s] if h in b.thr and (claim if (claim is not None and h == b.o) else b.thr[h]) <= max(m, b.m)]
        if len(parts) == 2:
            A, B = parts
            ca, cb = size(A[0]), size(B[0])
            la, lb = b.lits_of(A[0]), b.lits_of(B[0])
            for j in sorted({(claim if (claim is not None and h == b.o) else b.thr[h]) for h in outs}):
                for x in range(1, ca + 2):
                    y = j + 1 - x
                    if y < 1 or y > cb + 1:
                        continue
                    expr = f"{d1[(s, j)]}"
                    for (side, c, v, ls) in ((A, ca, x, la), (B, cb, y, lb)):
                        if v == c + 1:
                            for l in ls:
                                expr += f" {lit(-l)} +"
                        elif c > 1:
                            expr += f" {d2[(side[0], v)]} +"
                    p.pol(expr + " s")
            for h in outs:
                j = claim if (claim is not None and h == b.o) else b.thr[h]
                hi, lo = min(j, ca), max(0, j - cb)
                for q in range(hi, lo, -1):
                    p.rup([-tl(s, j), h, -tl(A[0], q)])
                p.rup([-tl(s, j), h])
        else:
            leaves = [x for _, x in parts]
            for h in outs:
                j = b.thr[h]

                def go(prefix):
                    trues = {l for l, val in zip(leaves, prefix) if val}
                    falses = len(prefix) - len(trues)
                    direct = falses > n - j
                    if not direct and falses == n - j:
                        direct = h in b.derive(s, trues | set(leaves[len(prefix):]))
                    if not direct:
                        direct = h in b.derive(s, trues)
                    if not direct:
                        go(prefix + [True])
                        go(prefix + [False])
                    p.rup([(-l if val else l) for l, val in zip(leaves, prefix)] + [-tl(s, j), h])

                go([])
    root = b.root
    n = size(root)
    unit = p.rup([-tl(root, m)])
    budget = p.pol(f"{d2[(root, m)]} {unit} {n - m + 1} * +")
    return budget, next_var


def prove(rd, pbp_path, tamper=None):
    """The whole proof for a reading that is refuted or tight. Returns (kind, derived clauses)."""
    b = rd.budget
    p = Pbp(pbp_path, len(rd.clauses))
    lower, z, row_ids, set_ids, next_var = prove_lower(p, rd, rd.nv, tamper)
    claim = None
    if tamper == "budget":
        claim = b.m - 1                     # one fewer than the network allows
    budget, next_var = prove_budget(p, b, next_var, claim)
    in_rows = {x for _, bs in rd.rows for x in bs}
    outside = [x for x in rd.S if x not in in_rows]
    k = (claim if claim is not None else b.m) - 1
    derived = []
    if rd.L > k:
        expr = f"{lower} {budget} +"
        for x in outside:
            expr += f" {lit(x)} +"
        p.pol(expr)
        p.finish(p.n)
        stats = (p.lines, p.terms)
        return "refuted", derived, stats
    # tight: the consequences
    both = p.pol(f"{lower} {budget} +")
    for x in outside:
        p.rup([-x])
        derived.append([-x])
    all_rows = " ".join(str(i) for i in row_ids) + " +" * (len(row_ids) - 1)
    sets_expr = ""
    for q, sid in zip(rd.sets, set_ids):
        sets_expr += f" {lit(-z[q[0]])} +" if sid is None else f" {sid} +"
    for r, (v, bs) in enumerate(rd.rows):
        if len(bs) < 2:
            continue
        others = [i for k2, i in enumerate(row_ids) if k2 != r]
        expr = " ".join(str(i) for i in others) + " +" * (len(others) - 1) + sets_expr + f" {budget} +"
        for x in outside:
            expr += f" {lit(x)} +"
        expr += f" {lit(z[2 * r])} + {lit(z[2 * r + 1])} +"
        p.pol(expr)                         # at most one of the row's relaxation literals
        for i in range(len(bs)):
            for j in range(i):
                p.rup([-bs[j], -bs[i]])
                derived.append([-bs[j], -bs[i]])
    for q, sid in zip(rd.sets, set_ids):
        expr = all_rows
        for q2, sid2 in zip(rd.sets, set_ids):
            if q2 is q:
                continue
            expr += f" {lit(-z[q2[0]])} +" if sid2 is None else f" {sid2} +"
        expr += f" {budget} +"
        for x in outside:
            expr += f" {lit(x)} +"
        p.pol(expr)
        p.rup([z[a] for a in q])
        derived.append([z[a] for a in q])
    p.finish()
    return "tight", derived, (p.lines, p.terms)


def run_veripb(veripb, cnf, pbp, timeout=3600):
    t0 = time.time()
    r = subprocess.run([str(veripb), str(cnf), str(pbp)], capture_output=True, text=True, timeout=timeout)
    return "s VERIFIED" in r.stdout, time.time() - t0, (r.stdout + r.stderr)[-600:]


# ---------------------------------------------------------------------------
# toys
# ---------------------------------------------------------------------------

class Enc:
    def __init__(self):
        self.nv = 0
        self.c = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.c.append(list(lits))


def net_totalizer(enc, xs, k):
    """One-way totalizer: outputs "at least j", j <= k + 1, by direct merges; the unit on k + 1."""
    def build(ls):
        if len(ls) == 1:
            return [ls[0]]
        a, b = build(ls[:len(ls) // 2]), build(ls[len(ls) // 2:])
        n = min(len(ls), k + 1)
        out = [enc.new() for _ in range(n)]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                if 1 <= i + j <= n:
                    cl = [out[i + j - 1]]
                    if i:
                        cl.append(-a[i - 1])
                    if j:
                        cl.append(-b[j - 1])
                    enc.add(*cl)
        return out
    out = build(xs)
    if len(out) > k:
        enc.add(-out[k])
        return True
    return False


def net_counter(enc, xs, k):
    """One-way sequential counter: s(i,j) "at least j of the first i", the unit on s(n, k + 1)."""
    prev = []
    for i, x in enumerate(xs):
        cur = [enc.new() for _ in range(min(i + 1, k + 1))]
        for j in range(len(cur)):
            if j < len(prev):
                enc.add(-prev[j], cur[j])
            if j == 0:
                enc.add(-x, cur[0])
            elif j - 1 < len(prev):
                enc.add(-x, -prev[j - 1], cur[j])
        prev = cur
    if len(prev) > k:
        enc.add(-prev[k])
        return True
    return False


def net_sort3(enc, xs, k):
    """Sorters of three inputs written out subset by subset, merged by odd-even merges of
    comparators cut at k + 1 outputs: the kind of network the break files hold."""
    def direct(ls):
        out = [enc.new() for _ in ls]
        for r in range(1, len(ls) + 1):
            for sub in itertools.combinations(ls, r):
                enc.add(*([-l for l in sub] + [out[r - 1]]))
        return out

    def comparator(a, b):
        hi, lo = enc.new(), enc.new()
        enc.add(-a, hi)
        enc.add(-b, hi)
        enc.add(-a, -b, lo)
        return hi, lo

    def merge(a, b):
        if not a:
            return list(b)
        if not b:
            return list(a)
        if len(a) == 1 and len(b) == 1:
            return list(comparator(a[0], b[0]))
        d = merge(a[0::2], b[0::2])
        e = merge(a[1::2], b[1::2])
        out = [d[0]]
        i = 0
        while i + 1 < len(d) or i < len(e):
            if i + 1 < len(d) and i < len(e):
                hi, lo = comparator(d[i + 1], e[i])
                out += [hi, lo]
            elif i + 1 < len(d):
                out.append(d[i + 1])
            else:
                out.append(e[i])
            i += 1
        return out

    def build(ls):
        if len(ls) <= 3:
            return direct(ls) if len(ls) > 1 else list(ls)
        return merge(build(ls[:len(ls) // 2]), build(ls[len(ls) // 2:]))[:k + 1]
    out = build(xs)
    if len(out) > k:
        enc.add(-out[k])
        return True
    return False


NETS = {"totalizer": net_totalizer, "counter": net_counter, "sort3": net_sort3}


def toy_few_exclusions(k, net="totalizer"):
    """Three rows with at most one x_i true and nothing said of the y_i; at most k of the b_i. The x
    patterns exclude each other and make one set; each y pattern is then a set of its own: four
    sets for three rows. Rows less sets is below zero, so there is no bound: `loose`, whatever k
    is. (With k = 0 exactly three patterns are true, one a row, so one of the four sets has none.)"""
    enc = Enc()
    x = [enc.new() for _ in range(3)]
    y = [enc.new() for _ in range(3)]
    b = [enc.new() for _ in range(3)]
    for i in range(3):
        enc.add(b[i], x[i], y[i])
        enc.add(b[i], -x[i], -y[i])
        for j in range(i):
            enc.add(-x[i], -x[j])
    NETS[net](enc, b, k)
    return enc


def toy_lone_patterns(k, net="totalizer", inner=False, n=6):
    """n rows, six or more; at most one x_i is true, and at most one of y4 .. yn; at most k of the
    b_i. The cover has the n x patterns as one set, the patterns of y4 .. yn as one, and those of
    y1, y2, y3 each as a set of its own: five sets for n rows, so at least n - 5 of the b_i are
    true. `inner` (six rows, a totalizer) adds a unit clause inside the network: "at least one of
    b1, b2, b3" is false. That is a second budget, of 0, over three rows whose cover needs four
    sets: it has no bound, and the first budget keeps its own."""
    enc = Enc()
    x = [enc.new() for _ in range(n)]
    y = [enc.new() for _ in range(n)]
    b = [enc.new() for _ in range(n)]
    for i in range(n):
        enc.add(b[i], x[i], y[i])
        enc.add(b[i], -x[i], -y[i])
        for j in range(i):
            enc.add(-x[i], -x[j])
            if j >= 3:
                enc.add(-y[i], -y[j])
    NETS[net](enc, b, k)
    if inner:
        assert net == "totalizer" and n == 6
        # "at least one of b1, b2, b3": the one variable of the network that b1 alone implies
        vs = [l for c in enc.c if len(c) == 2 and -b[0] in c for l in c if l > b[-1]]
        assert len(vs) == 1, vs
        enc.add(-vs[0])
    return enc


def toy_rows(n, k, net="totalizer"):
    """n rows of two variables x_i, y_i that differ unless b_i; at most one x_i is true and at most
    one y_i; at most k of the b_i. With all b_i false every row is "x" or "y", and only one of each
    fits: at least n - 2 of the b_i are true."""
    enc = Enc()
    x = [enc.new() for _ in range(n)]
    y = [enc.new() for _ in range(n)]
    b = [enc.new() for _ in range(n)]
    for i in range(n):
        enc.add(b[i], x[i], y[i])
        enc.add(b[i], -x[i], -y[i])
    for i in range(n):
        for j in range(i):
            enc.add(-x[i], -x[j])
            enc.add(-y[i], -y[j])
    NETS[net](enc, b, k)
    return enc


def toy_break(n, k, net="sort3", triple=False):
    """A double round robin of n teams in 2(n - 1) rounds, written the way the break files are:
    g(i,j,r) "i plays j at home in round r", h(t,r) "t is at home in round r", b(t,r) "t has a
    break between rounds r and r + 1" (the same venue twice), at most k breaks; the second half
    mirrors nothing, but every two teams meet once in each half."""
    enc = Enc()
    half = n - 1
    rounds = 2 * half
    g = {(i, j, r): enc.new() for i in range(n) for j in range(n) if i != j for r in range(rounds)}
    h = {(t, r): enc.new() for t in range(n) for r in range(rounds)}
    b = {(t, r): enc.new() for t in range(n) for r in range(rounds - 1)}
    for (i, j, r), v in g.items():
        enc.add(-v, h[(i, r)])
        enc.add(-v, -h[(j, r)])
    for t in range(n):
        for r in range(rounds):
            games = [g[(t, j, r)] for j in range(n) if j != t] + [g[(j, t, r)] for j in range(n) if j != t]
            enc.add(*games)
            for a in range(len(games)):
                for c in range(a):
                    enc.add(-games[a], -games[c])
    for i in range(n):
        for j in range(n):
            if i != j:
                enc.add(*[g[(i, j, r)] for r in range(rounds)])
            if i < j:
                for hh in range(2):
                    enc.add(*[g[(a, c, r)] for r in range(hh * half, (hh + 1) * half) for a, c in ((i, j), (j, i))])
    for t in range(n):
        for r in range(rounds - 1):
            enc.add(b[(t, r)], h[(t, r)], h[(t, r + 1)])
            enc.add(b[(t, r)], -h[(t, r)], -h[(t, r + 1)])
    if triple:
        # a second constraint over the breaks, as the "triple" files have: no three rounds in a
        # row that each have a break somewhere
        anyb = []
        for r in range(rounds - 1):
            a = enc.new()
            anyb.append(a)
            for t in range(n):
                enc.add(a, -b[(t, r)])
            enc.add(-a, *[b[(t, r)] for t in range(n)])
        for r in range(rounds - 3):
            enc.add(-anyb[r], -anyb[r + 1], -anyb[r + 2])
    NETS[net](enc, [b[(t, r)] for t in range(n) for r in range(rounds - 1)], k)
    return enc


def renamed(enc, seed):
    """The same formula with variables renamed, some negated, clauses and literals shuffled."""
    rng = random.Random(seed)
    perm = list(range(1, enc.nv + 1))
    rng.shuffle(perm)
    sign = [rng.choice((1, -1)) for _ in range(enc.nv + 1)]
    out = Enc()
    out.nv = enc.nv
    for c in enc.c:
        d = [sign[abs(l)] * perm[abs(l) - 1] * (1 if l > 0 else -1) for l in c]
        rng.shuffle(d)
        out.c.append(d)
    rng.shuffle(out.c)
    return out


def check_toy(args, name, enc, want, tamper=None, want_ok=True):
    rd = Reading(enc.nv, enc.c)
    got = rd.status
    line = f"{name}: status={got}"
    ok = got == want
    if rd.budget is not None and not rd.budget.why and hasattr(rd, "L"):
        line += f" budget={rd.k} rows={len(rd.rows)} sets={len(rd.sets)} bound={rd.L} split={rd.p}"
    elif rd.why:
        line += f" ({rd.why})"
    if ok and got in ("refuted", "tight"):
        with tempfile.TemporaryDirectory() as d:
            cnf, pbp = os.path.join(d, "f.cnf"), os.path.join(d, "f.pbp")
            write_cnf(cnf, enc.nv, enc.c)
            kind, derived, stats = prove(rd, pbp, tamper)
            verified, secs, tail = run_veripb(args.veripb, cnf, pbp)
            line += f" lines={stats[0]} derived={len(derived)} veripb={'verified' if verified else 'rejected'}"
            ok = verified == want_ok
            if not ok:
                line += "\n" + tail
    print(("ok   " if ok else "FAIL ") + line)
    return ok


def selftest(args):
    ok = True
    # a budget of 0: as many sets as rows is a true equality; more sets than rows is no bound
    for net in NETS:
        ok &= check_toy(args, f"rows 2, budget 0, {net}", toy_rows(2, 0, net), "tight")
        ok &= check_toy(args, f"three rows, four sets, budget 0, {net}", toy_few_exclusions(0, net), "loose")
    ok &= check_toy(args, "three rows, four sets, budget 1", toy_few_exclusions(1, "totalizer"), "loose")
    # sets of one pattern, and a unit clause inside the network (a second budget, without a bound)
    for net in NETS:
        ok &= check_toy(args, f"lone patterns, budget 0, {net}", toy_lone_patterns(0, net), "refuted")
        ok &= check_toy(args, f"lone patterns, budget 1, {net}", toy_lone_patterns(1, net), "tight")
    ok &= check_toy(args, "lone patterns, budget 2", toy_lone_patterns(2), "loose")
    for net in NETS:
        ok &= check_toy(args, f"lone patterns, eight rows, budget 2, {net}", toy_lone_patterns(2, net, n=8), "refuted")
        ok &= check_toy(args, f"lone patterns, eight rows, budget 3, {net}", toy_lone_patterns(3, net, n=8), "tight")
    for k, want in ((0, "refuted"), (1, "tight"), (3, "loose")):
        ok &= check_toy(args, f"lone patterns, budget {k}, a unit clause inside the network", toy_lone_patterns(k, inner=True), want)
    # the toy of the write-up: four rows, at most one "x" row and one "y" row, at most one b
    for net in NETS:
        ok &= check_toy(args, f"rows 4, budget 1, {net}", toy_rows(4, 1, net), "refuted")
        ok &= check_toy(args, f"rows 4, budget 2, {net}", toy_rows(4, 2, net), "tight")
        ok &= check_toy(args, f"rows 4, budget 3, {net}", toy_rows(4, 3, net), "loose")
        ok &= check_toy(args, f"rows 7, budget 4, {net}", toy_rows(7, 4, net), "refuted")
        ok &= check_toy(args, f"rows 7, budget 5, {net}", toy_rows(7, 5, net), "tight")
    for seed in range(3):
        ok &= check_toy(args, f"rows 6, budget 3, sort3, renamed {seed}", renamed(toy_rows(6, 3, "sort3"), seed), "refuted")
        ok &= check_toy(args, f"rows 6, budget 4, counter, renamed {seed}", renamed(toy_rows(6, 4, "counter"), seed), "tight")
    # the schedule toys: four teams, the bound is 2 (n - 2) = 4
    for net in NETS:
        ok &= check_toy(args, f"schedule 4 teams, budget 3, {net}", toy_break(4, 3, net), "refuted")
        ok &= check_toy(args, f"schedule 4 teams, budget 4, {net}", toy_break(4, 4, net), "tight")
    ok &= check_toy(args, "schedule 4 teams, budget 6, sort3", toy_break(4, 6, "sort3"), "loose")
    ok &= check_toy(args, "schedule 4 teams, budget 3, second constraint", toy_break(4, 3, "sort3", triple=True), "refuted")
    ok &= check_toy(args, "schedule 4 teams, budget 4, renamed", renamed(toy_break(4, 4, "sort3"), 5), "tight")
    ok &= check_toy(args, "schedule 6 teams, budget 7, sort3", toy_break(6, 7, "sort3"), "refuted")
    # an output whose count is above the root's: "both of the first pair and both of the second"
    # (four of the first half) as one more output of the first half, feeding the root. No lemma
    # needs it, and the proof's variables t(S, j) are made up to the root's count only
    e = toy_rows(8, 1, "totalizer")
    root = -next(c[0] for c in e.c if len(c) == 1)
    two = [next(l for l in c if l > 0) for c in e.c if len(c) == 3 and (set(c) >= {-17, -18} or set(c) >= {-19, -20})]
    assert len(two) == 2, two
    high = e.new()
    e.add(-two[0], -two[1], high)
    e.add(-high, root)
    ok &= check_toy(args, "rows 8, budget 1, an output above the root's count", e, "refuted")
    # no budget, no rows
    e = toy_rows(4, 1, "totalizer")
    e.c = [c for c in e.c if len(c) != 1]
    ok &= check_toy(args, "rows 4 without the unit clause", e, "none")
    # false proofs have to be rejected
    ok &= check_toy(args, "false: a row clause without its second pattern", toy_rows(4, 1, "totalizer"), "refuted", tamper="row", want_ok=False)
    ok &= check_toy(args, "false: the budget claimed one lower", toy_rows(4, 2, "sort3"), "tight", tamper="budget", want_ok=False)
    ok &= check_toy(args, "false: the budget claimed one lower (schedule)", toy_break(4, 4, "sort3"), "tight", tamper="budget", want_ok=False)
    print("selftest", "passed" if ok else "FAILED")
    return 0 if ok else 1


def on_file(args):
    t0 = time.time()
    nv, clauses = read_cnf(args.cnf)
    rd = Reading(nv, clauses)
    t1 = time.time()
    b = rd.budget
    print(f"file {args.cnf}")
    print(f"  variables {nv} clauses {len(clauses)} relaxation_literals {len(getattr(rd, 'R', {}))}")
    if b is None:
        print(f"  status=none ({rd.why}) read_seconds={t1 - t0:.1f}")
        return 0
    print(f"  budget: at most {rd.k} of {len(rd.S)} inputs; heads {len(b.order)} nodes {len(b.nodes)}")
    print(f"  chains {len(rd.chains)} lengths {sorted({len(v) for v, _ in rd.chains})}")
    for p, rows, sets, L in rd.tried:
        print(f"  split {p}: rows {rows} sets {sets} bound {L}")
    print(f"  status={rd.status} read_seconds={t1 - t0:.1f}")
    if rd.status not in ("refuted", "tight") or args.no_proof:
        return 0
    d = args.keep or tempfile.mkdtemp()
    os.makedirs(d, exist_ok=True)
    cnf, pbp = os.path.join(d, "f.cnf"), os.path.join(d, "f.pbp")
    write_cnf(cnf, nv, clauses)
    t2 = time.time()
    kind, derived, stats = prove(rd, pbp)
    t3 = time.time()
    verified, secs, tail = run_veripb(args.veripb, cnf, pbp)
    print(f"  proof: lines {stats[0]} terms {stats[1]} bytes {os.path.getsize(pbp)} written_in {t3 - t2:.1f} s; "
          f"derived clauses {len(derived)}; veripb {'verified' if verified else 'REJECTED'} in {secs:.1f} s")
    if not verified:
        print(tail)
    return 0 if verified else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mode", choices=["selftest", "file"])
    ap.add_argument("cnf", nargs="?")
    ap.add_argument("--veripb", default=str(VERIPB))
    ap.add_argument("--keep", help="a folder for the proof and the formula")
    ap.add_argument("--no-proof", action="store_true")
    args = ap.parse_args()
    if args.mode == "selftest":
        return selftest(args)
    return on_file(args)


if __name__ == "__main__":
    sys.exit(main())
