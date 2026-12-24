#!/usr/bin/env python3
"""The social golfer "context" encoding, read back (bead SAT-playground-d96.102).
Measurement only, no solver code.

Social golfer g-s-w: N = g * s players play for w weeks in g groups of s, and no
two players share a group twice.  The `ContextModel_*` formulas of the 2023
main track write a schedule without any group variable:

  m(t, a, b)    "players a and b share a group in week t", one variable for
                every week and every pair of players: per week an equivalence
                relation on the players;
  c(t, a, j, k) a counter: "a has k partners among the players 1..j", for
                k = 0..s-1, exactly one k true for every (t, a, j).

The clause kinds (per week t; the numbers are those of 6-4-6, 88,110 in all):

  partner   one clause per player a: some m(t, a, b) is true            144
  fixed     a unit m(t, t, N): players t and N share a group in week t    6
  trans     for every three players, three clauses "two of the three
            pairs together give the third"                           36,432
  once      for every pair and every two weeks: not together in both  4,140
  base      c(t, a, 1, .) from m(t, 1, a): two two-literal clauses
            (a > 1), or the unit c(t, 1, 1, 0)                     276 + 6
  inc       m(t, a, j) and c(t, a, j-1, k) give c(t, a, j, k+1),
            for k = 0..s-2                                            9,522
  keep      not m(t, a, j) and c(t, a, j-1, k) give c(t, a, j, k),
            for k = 0..s-1                                           12,696
  copy      at a's own position: c(t, a, a-1, k) gives c(t, a, a, k)    552
  cell      exactly one k for every (t, a, j): one clause of s
            literals and its pairwise exclusions                3,456 + 20,736
  final     the unit c(t, a, N, s-1): a has s - 1 partners              144

There is no clause for "m(t, a, j) and c(t, a, j-1, s-1)": a player with more
than s - 1 partners leaves the next counter cell free.  So the formula asks
for groups of AT LEAST s players; a schedule with groups of exactly s is a
model, and a model may hold a larger group.

  read CNF [--json OUT]   the reading by meaning (nothing here knows the
                          numbering), every clause given a kind, the kinds
                          built again from the roles and compared with the
                          file as multisets
  gen G S W OUT           write the encoding with the files' numbering
  same CNF                gen for the reading's g, s, w against the file:
                          the same clauses with the same variable numbers?
  check CNF MODEL         a model (a solver's output with v lines) to a
                          schedule and back: both ways
  walk CNF [--seed N] [--seconds S] [--model FILE] [--search-args '...']
                          read, search over schedules with swap moves
                          (tools/golfer-swap), map the schedule back to every
                          variable, check it against every clause here and
                          with tools/verify_sat.py
  run --out DIR --cnf PATH ... [--seeds 0,1] [--seconds 1800] [--cores 34,35]
                          one walk per formula and seed, each on its own
                          core; DIR/results.tsv
  toy                     4 players, 2 groups of 2, 3 weeks, followed by hand
  selftest                the toy, a model with a larger group, broken files

How the reading goes (by meaning; the variable numbers are not used):
1. Three variables with all three clauses (-x -y z), (-x -z y), (-y -z x)
   are a triangle of pair variables.  The pair variables connected through
   triangles are one week's relation; with C(N,2) of them, the N players are
   the N sets of N - 1 pair variables that share a player (found from the
   triangles alone).
2. Two-literal clauses (-m -m') between weeks say that m and m' are the same
   pair; they match the players of the weeks.
3. Every other variable lies in an exactly-one constraint of s literals, a
   counter cell.  Clauses (-m -x y) and (m -x y) link a cell to the next one of
   a chain; a chain's pair variables are those of one player, and the order
   in which it reads them is the players' order 1..N (the same in every
   chain).  The values 0..s-1 of a cell follow from the links.
4. Every clause must be of a kind above, and the kinds built again from the
   roles must be the file's clauses exactly, or the reading refuses the file.

The 2026 suite is not read (plan section 8: it is the holdout).
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import lzma
import math
import os
import queue
import shlex
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SEARCH = ROOT / "tools" / "golfer-swap" / "target" / "release" / "golfer-swap"
VERIFY = ROOT / "tools" / "verify_sat.py"

KINDS = ["partner", "fixed", "trans", "once", "base", "base-unit", "inc", "keep", "copy",
         "cell-one", "cell-excl", "final"]


class Refuse(Exception):
    """The file is not this encoding; the message says where the reading stopped."""


def read_cnf(path):
    path = str(path)
    if "sat-comp-2026" in os.path.realpath(path):
        raise SystemExit("the 2026 suite is the holdout and is not read")
    op = lzma.open if path.endswith(".xz") else gzip.open if path.endswith(".gz") else open
    nv, clauses, cur = 0, [], []
    with op(path, "rt") as f:
        for line in f:
            if not line.strip() or line[0] in "c%":
                continue
            if line[0] == "p":
                nv = int(line.split()[2])
                continue
            for tok in line.split():
                x = int(tok)
                if x == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(x)
    assert not cur, "the last clause has no 0"
    return nv, clauses


def choose2(n):
    return n * (n - 1) // 2


# ---------------------------------------------------------------------------
# The reading
# ---------------------------------------------------------------------------

def read_context(nv, clauses):
    """Roles of every variable, or Refuse.  Returns a dict:
    N, s, g, w; pair[t][(a, b)] (a < b, names 1..N) the variable of the pair in
    week t; cell[t][a][j] the list of the s variables of c(t, a, j, .) by value;
    fixed: (t, a, b) for every unit on a pair variable; kinds: clause counts."""
    # 1. triangles
    tern = defaultdict(set)
    for c in clauses:
        if len(c) == 3 and sum(l > 0 for l in c) == 1:
            vs = frozenset(abs(l) for l in c)
            if len(vs) == 3:
                tern[vs].add(next(l for l in c if l > 0))
    triset = {vs for vs, ps in tern.items() if len(ps) == 3}
    if not triset:
        raise Refuse("no three variables with all three clauses 'two together give the third'")
    pv = set().union(*triset)
    adj = defaultdict(set)
    third = {}
    for t in triset:
        a, b, c = sorted(t)
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            adj[x].add(y)
            adj[y].add(x)
            key = frozenset((x, y))
            if key in third:
                raise Refuse(f"pair variables {x} and {y} lie in two triangles")
            third[key] = z
    # 2. relations: connected components, then the players as stars
    comp = {}
    comps = []
    for v in sorted(pv, reverse=True):
        if v in comp:
            continue
        stack, mem = [v], []
        comp[v] = len(comps)
        while stack:
            x = stack.pop()
            mem.append(x)
            for y in adj[x]:
                if y not in comp:
                    comp[y] = len(comps)
                    stack.append(y)
        comps.append(mem)
    rels = []  # per relation: edge_of[(p, q)] -> var for star indices p < q, ends[var] -> (p, q)
    N = None
    for E in comps:
        n = len(E)
        nn = (1 + math.isqrt(1 + 8 * n)) // 2
        if choose2(nn) != n or nn < 3:
            raise Refuse(f"a relation with {n} pair variables: not C(N,2)")
        if N is None:
            N = nn
        elif N != nn:
            raise Refuse(f"relations over {N} and over {nn} players")
        e0 = max(E)
        A = adj[e0]
        if len(A) != 2 * (N - 2):
            raise Refuse(f"pair variable {e0} shares triangles with {len(A)} others, not {2 * (N - 2)}")
        partner = {f: third[frozenset((e0, f))] for f in A}
        f0 = max(A)
        side1 = {f0} | {f for f in A if f in adj[f0] and f != partner[f0]}
        side2 = A - side1
        if len(side1) != N - 2 or {partner[f] for f in side1} != side2:
            raise Refuse(f"the pair variables around {e0} do not fall into two players' sets")
        stars = [frozenset({e0} | side1), frozenset({e0} | side2)]
        for f in sorted(side1, reverse=True):
            g = partner[f]
            stars.append(frozenset({f, g} | ((adj[f] & adj[g]) - {e0})))
        ends = defaultdict(list)
        for p, st in enumerate(stars):
            if len(st) != N - 1:
                raise Refuse(f"a player's set of {len(st)} pair variables, not {N - 1}")
            for e in st:
                ends[e].append(p)
        if len(ends) != n or any(len(ps) != 2 for ps in ends.values()):
            raise Refuse("a pair variable does not lie in exactly two players' sets")
        edge_of = {tuple(ps): e for e, ps in ends.items()}
        if len(edge_of) != n:
            raise Refuse("two pair variables for one pair of players")
        ntri = 0
        for i, j, k in itertools.combinations(range(N), 3):
            if frozenset((edge_of[i, j], edge_of[i, k], edge_of[j, k])) not in triset:
                raise Refuse("three players without their three transitivity clauses")
            ntri += 1
        rels.append({"edges": set(E), "stars": stars, "edge_of": edge_of,
                     "ends": {e: tuple(ps) for e, ps in ends.items()}})
    if sum(choose2(N) * (N - 2) // 3 for _ in rels) != len(triset):
        raise Refuse("triangles outside the relations")
    W = len(rels)

    # 3. one pass over the clauses: every clause gets a kind or the file is refused
    kinds = Counter()
    kind_of = [None] * len(clauses)
    fixed_vars, cell_units, cross = [], [], []
    cells_alo, amo = [], set()
    base_zero, base_one = {}, {}      # cell var -> pair var
    inc, keep, copy = [], [], []      # (m, a, b), (m, a, b), (a, b)
    star_sets = {st for r in rels for st in r["stars"]}
    for idx, c in enumerate(clauses):
        L = len(c)
        if len({abs(l) for l in c}) != L:
            raise Refuse(f"clause {idx + 1} repeats a variable: {c}")
        pos = [l for l in c if l > 0]
        neg = [-l for l in c if l < 0]
        inp = [abs(l) in pv for l in c]
        k = None
        if all(inp):
            if L == 1 and pos:
                fixed_vars.append(c[0])
                k = "fixed"
            elif L == 3 and len(pos) == 1 and frozenset(abs(l) for l in c) in triset:
                k = "trans"
            elif L == 2 and not pos:
                cross.append((neg[0], neg[1]))
                k = "once"
            elif not neg and frozenset(c) in star_sets:
                k = "partner"
        elif not any(inp):
            if L == 1 and pos:
                cell_units.append(c[0])
                k = "cell-unit"   # base-unit or final, told apart below
            elif L >= 2 and not neg:
                cells_alo.append(list(c))
                k = "cell-one"
            elif L == 2 and not pos:
                amo.add(frozenset(neg))
                k = "cell-excl"
            elif L == 2 and len(pos) == 1:
                copy.append((neg[0], pos[0]))
                k = "copy"
        elif sum(inp) == 1:
            m = next(l for l in c if abs(l) in pv)
            rest_pos = [l for l in pos if l != m]
            rest_neg = [x for x in neg if x != -m]
            if L == 2 and m > 0 and len(rest_pos) == 1:
                if rest_pos[0] in base_zero:
                    raise Refuse(f"two base clauses for {rest_pos[0]}")
                base_zero[rest_pos[0]] = m
                k = "base"
            elif L == 2 and m < 0 and len(rest_pos) == 1:
                if rest_pos[0] in base_one:
                    raise Refuse(f"two base clauses for {rest_pos[0]}")
                base_one[rest_pos[0]] = -m
                k = "base"
            elif L == 3 and len(rest_pos) == 1 and len(rest_neg) == 1:
                if m < 0:
                    inc.append((-m, rest_neg[0], rest_pos[0]))
                    k = "inc"
                else:
                    keep.append((m, rest_neg[0], rest_pos[0]))
                    k = "keep"
        if k is None:
            raise Refuse(f"clause {idx + 1} is of no kind of the encoding: {c[:8]}{'...' if L > 8 else ''}")
        kind_of[idx] = k
        kinds[k] += 1

    # 4. the same pair in different weeks; the players matched across weeks
    cls = {v: v for v in pv}

    def find(x):
        while cls[x] != x:
            cls[x] = cls[cls[x]]
            x = cls[x]
        return x

    for a, b in cross:
        if comp[a] == comp[b]:
            raise Refuse(f"clause (-{a} -{b}) excludes two pairs of one week")
        cls[find(a)] = find(b)
    members = defaultdict(list)
    for v in pv:
        members[find(v)].append(v)
    for root, mem in members.items():
        if sorted(comp[v] for v in mem) != list(range(W)):
            raise Refuse(f"pair variable {root}: its 'not in both weeks' clauses do not reach every week once")
    ref = {frozenset(find(e) for e in st): p for p, st in enumerate(rels[0]["stars"])}
    if len(ref) != N:
        raise Refuse("two players of the first week with the same pairs")
    for r in rels:
        r["pid"] = []
        for st in r["stars"]:
            key = frozenset(find(e) for e in st)
            if key not in ref:
                raise Refuse("a player of one week matches no player of the first week")
            r["pid"].append(ref[key])
        if sorted(r["pid"]) != list(range(N)):
            raise Refuse("the players of a week are not matched one to one")
    # pair variable of week t and players p < q (ids of the first week's stars), and back
    pvar, pends = [], {}
    for t, r in enumerate(rels):
        d = {}
        for (i, j), e in r["edge_of"].items():
            p, q = sorted((r["pid"][i], r["pid"][j]))
            d[p, q] = e
            pends[e] = (t, p, q)
        pvar.append(d)

    # 5. counter cells
    cell_of = {}
    for ci, c in enumerate(cells_alo):
        for x in c:
            if x in cell_of:
                raise Refuse(f"variable {x} lies in two positive clauses of counter variables")
            cell_of[x] = ci
        for x, y in itertools.combinations(c, 2):
            if frozenset((x, y)) not in amo:
                raise Refuse(f"no clause excludes {x} and {y} of one counter cell")
    if not cells_alo:
        raise Refuse("no counter cells")
    s = len(cells_alo[0])
    if any(len(c) != s for c in cells_alo):
        raise Refuse("counter cells of different sizes")
    if len(amo) != len(cells_alo) * choose2(s) or kinds["cell-excl"] != len(amo):
        raise Refuse("exclusion clauses that belong to no counter cell")
    others = set(range(1, nv + 1)) - pv
    if set(cell_of) != others:
        raise Refuse(f"{len(others - set(cell_of))} variables are neither pair variables nor in a counter cell")
    if N % s:
        raise Refuse(f"{N} players do not fall into groups of {s}")

    # 6. the links between cells: every cell is reached in exactly one way
    how = {}   # cell -> ("step", A, m) | ("copy", A) | ("base", m) | ("unit",)
    kmap = defaultdict(dict)   # cell B -> {a: b} same value
    imap = defaultdict(dict)   # cell B -> {a: b} value plus one

    def link(B, h):
        if how.setdefault(B, h) != h:
            raise Refuse(f"counter cell of {cells_alo[B][0]} is reached in two ways")

    for m, a, b in keep:
        link(cell_of[b], ("step", cell_of[a], m))
        if kmap[cell_of[b]].setdefault(a, b) != b:
            raise Refuse(f"two 'keep' clauses from {a}")
    for m, a, b in inc:
        link(cell_of[b], ("step", cell_of[a], m))
        if imap[cell_of[b]].setdefault(a, b) != b:
            raise Refuse(f"two 'plus one' clauses from {a}")
    for a, b in copy:
        link(cell_of[b], ("copy", cell_of[a]))
        if kmap[cell_of[b]].setdefault(a, b) != b:
            raise Refuse(f"two copies from {a}")
    for b, m in base_zero.items():
        link(cell_of[b], ("base", m))
    for b, m in base_one.items():
        link(cell_of[b], ("base", m))
    unit_cells = defaultdict(list)
    for x in cell_units:
        unit_cells[cell_of[x]].append(x)
    succ = {}
    for B, h in how.items():
        if h[0] in ("step", "copy"):
            if h[1] in succ:
                raise Refuse("a counter cell with two successors")
            succ[h[1]] = B
            if len(kmap[B]) != s or len(set(kmap[B].values())) != s:
                raise Refuse("a link between two cells does not carry every value")
            if h[0] == "step" and (len(imap[B]) != s - 1 or len(set(imap[B].values())) != s - 1):
                raise Refuse("a link does not have s - 1 'plus one' clauses")
            if h[0] == "copy" and B in imap:
                raise Refuse("a copy link with 'plus one' clauses")
    starts = [B for B in range(len(cells_alo)) if B not in how or how[B][0] == "base"]
    order = None
    cellv = [dict() for _ in range(W)]   # (owner, position) -> vars by value
    final_units, base_units = [], []
    seen_cells = 0
    for B0 in starts:
        chain = [B0]
        while chain[-1] in succ:
            chain.append(succ[chain[-1]])
        seen_cells += len(chain)
        if len(chain) != N:
            raise Refuse(f"a counter chain of {len(chain)} cells, not {N}")
        # values: threads of equal value along the chain, ordered by the 'plus one' clauses
        thread = {x: x for x in cells_alo[B0]}
        for B in chain[1:]:
            for a, b in kmap[B].items():
                thread[b] = thread[a]
        nxt = {}
        for B in chain[1:]:
            for a, b in imap[B].items():
                if nxt.setdefault(thread[a], thread[b]) != thread[b]:
                    raise Refuse("the 'plus one' clauses of a chain disagree")
        if len(nxt) != s - 1 or len(set(nxt.values())) != s - 1:
            raise Refuse("a chain without a full order of its values")
        first = (set(nxt) - set(nxt.values())).pop()
        rank = {first: 0}
        x = first
        while x in nxt:
            rank[nxt[x]] = rank[x] + 1
            x = nxt[x]
        if len(rank) != s:
            raise Refuse("a chain's values do not form one order")
        vals = lambda B: sorted(cells_alo[B], key=lambda x: rank[thread[x]])
        # the owner and the order of the positions
        ms = []
        if B0 in how:
            m0 = how[B0][1]
            z = [b for b in cells_alo[B0] if base_zero.get(b) == m0]
            o = [b for b in cells_alo[B0] if base_one.get(b) == m0]
            if len(z) != 1 or len(o) != 1 or rank[thread[z[0]]] != 0 or rank[thread[o[0]]] != 1:
                raise Refuse("a chain's first cell is not 'the pair of the first player'")
            if unit_cells.get(B0):
                raise Refuse("a unit on a chain's first cell that a pair sets")
            ms.append(m0)
        else:
            u = unit_cells.get(B0, [])
            if len(u) != 1 or rank[thread[u[0]]] != 0:
                raise Refuse("a chain's first cell is neither set by a pair nor the unit 'zero'")
            base_units.append(u[0])
            ms.append(None)
        for B in chain[1:]:
            ms.append(how[B][2] if how[B][0] == "step" else None)
            if unit_cells.get(B) and B != chain[-1]:
                raise Refuse("a unit inside a counter chain")
        if ms.count(None) != 1:
            raise Refuse("a chain without exactly one position of its own")
        real = [m for m in ms if m is not None]
        t = pends[real[0]][0]
        if any(pends[m][0] != t for m in real):
            raise Refuse("a chain reads pairs of two weeks")
        cnt = Counter(p for m in real for p in pends[m][1:])
        owner = [p for p, k in cnt.items() if k == N - 1]
        if len(owner) != 1 or len(cnt) != N:
            raise Refuse("a chain's pairs are not the pairs of one player")
        owner = owner[0]
        seq = []
        for m in ms:
            if m is None:
                seq.append(owner)
            else:
                _, p, q = pends[m]
                seq.append(q if p == owner else p)
        if order is None:
            order = seq
        elif order != seq:
            raise Refuse("two chains read the players in different orders")
        fu = unit_cells.get(chain[-1], [])
        if chain[-1] == B0:
            raise Refuse("a chain of one cell")
        if len(fu) != 1 or rank[thread[fu[0]]] != s - 1:
            raise Refuse("a chain does not end in the unit 'value s - 1'")
        final_units.append(fu[0])
        for j, B in enumerate(chain):
            if (owner, j) in cellv[t]:
                raise Refuse("two chains for one player and week")
            cellv[t][owner, j] = vals(B)
    if seen_cells != len(cells_alo) or len(starts) != W * N:
        raise Refuse("counter cells outside the chains (a cycle, or a missing chain)")
    if sorted(order) != list(range(N)):
        raise Refuse("a chain does not read every player once")
    name = {p: j + 1 for j, p in enumerate(order)}   # the chain order is the players' order
    kinds["base-unit"] = len(base_units)
    kinds["final"] = len(final_units)
    assert kinds["cell-unit"] == len(base_units) + len(final_units)
    del kinds["cell-unit"]

    rd = {"nv": nv, "N": N, "s": s, "g": N // s, "w": W,
          "pair": [{tuple(sorted((name[p], name[q]))): e for (p, q), e in d.items()} for d in pvar],
          "cell": [{a: {} for a in range(1, N + 1)} for _ in range(W)],
          "fixed": sorted((pends[v][0], *sorted((name[pends[v][1]], name[pends[v][2]]))) for v in fixed_vars),
          "kinds": dict(kinds)}
    for t in range(W):
        for (p, j), vs in cellv[t].items():
            rd["cell"][t][name[p]][j + 1] = vs
    # 7. the encoding built again from the roles is the file, clause for clause
    want = Counter(frozenset(c) for _, c in clauses_of(rd))
    have = Counter(frozenset(c) for c in clauses)
    if want != have:
        miss = sum((want - have).values())
        extra = sum((have - want).values())
        raise Refuse(f"built again from the roles: {miss} clauses the file lacks, {extra} it has besides")
    built = Counter(k for k, _ in clauses_of(rd))
    assert built == kinds, (built, kinds)
    return rd


def clauses_of(rd):
    """The encoding from the roles: (kind, clause) for every clause."""
    N, s, W = rd["N"], rd["s"], rd["w"]
    P = range(1, N + 1)
    for t in range(W):
        m = rd["pair"][t]
        c = rd["cell"][t]
        pr = lambda a, b: m[(a, b) if a < b else (b, a)]
        for a in P:
            yield "partner", [pr(a, b) for b in P if b != a]
        for a, b, d in itertools.combinations(P, 3):
            x, y, z = pr(a, b), pr(a, d), pr(b, d)
            yield "trans", [-x, -y, z]
            yield "trans", [-x, -z, y]
            yield "trans", [-y, -z, x]
        for t2 in range(t + 1, W):
            for key, e in m.items():
                yield "once", [-e, -rd["pair"][t2][key]]
        for a in P:
            if a == 1:
                yield "base-unit", [c[1][1][0]]
            else:
                yield "base", [-pr(1, a), c[a][1][1]]
                yield "base", [pr(1, a), c[a][1][0]]
            for j in range(2, N + 1):
                if j == a:
                    for k in range(s):
                        yield "copy", [-c[a][j - 1][k], c[a][j][k]]
                else:
                    for k in range(s - 1):
                        yield "inc", [-pr(a, j), -c[a][j - 1][k], c[a][j][k + 1]]
                    for k in range(s):
                        yield "keep", [pr(a, j), -c[a][j - 1][k], c[a][j][k]]
            for j in P:
                yield "cell-one", list(c[a][j])
                for x, y in itertools.combinations(c[a][j], 2):
                    yield "cell-excl", [-x, -y]
            yield "final", [c[a][N][s - 1]]
    for t, a, b in rd["fixed"]:
        yield "fixed", [rd["pair"][t][a, b]]


# ---------------------------------------------------------------------------
# The generator: the encoding with the files' variable numbers
# ---------------------------------------------------------------------------

def numbering(g, s, w, up=False):
    """The roles of gen(g, s, w), in the form read_context returns.  The files
    number the pair variables first and then the cells, with the weeks and the
    players in the order of their names as text ("1", "10", "11", ..., "2",
    "20", ...).  Five of the seven files of the 2023 track (`.bul_.dimacs`)
    count downwards from the last variable; `8_4_9` and `8_4_10`
    (`.bul.dimacs`) count upwards from 1 (`up`)."""
    N = g * s
    by_text = sorted(range(1, N + 1), key=str)
    weeks = sorted(range(w), key=lambda t: str(t + 1))
    nv = w * choose2(N) + w * N * N * s
    num = (lambda u: u) if up else (lambda u: nv + 1 - u)
    u = 0
    pair = [dict() for _ in range(w)]
    for t in weeks:
        for a in by_text:
            for b in by_text:
                if a < b:
                    u += 1
                    pair[t][a, b] = num(u)
    cell = [{a: {} for a in range(1, N + 1)} for _ in range(w)]
    for t in weeks:
        for a in by_text:
            for j in by_text:
                cell[t][a][j] = [num(u + k + 1) for k in range(s)]
                u += s
    assert u == nv
    fixed = [(t, t + 1, N) for t in range(w)]
    return {"nv": nv, "N": N, "s": s, "g": g, "w": w, "pair": pair, "cell": cell, "fixed": fixed}


GEN_ORDER = ["partner", "fixed", "trans", "once", "base", "base-unit", "inc", "keep", "copy",
             "cell-excl", "cell-one", "final"]


def gen(g, s, w, up=False):
    if w > g * s - 1:
        raise SystemExit("more weeks than a player has possible partners' weeks (the units need w < N)")
    rd = numbering(g, s, w, up)
    by_kind = defaultdict(list)
    for k, c in clauses_of(rd):
        by_kind[k].append(c)
    clauses = [c for k in GEN_ORDER for c in by_kind[k]]
    return rd, clauses


def write_cnf(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


# ---------------------------------------------------------------------------
# Schedules and models, both ways
# ---------------------------------------------------------------------------

def assignment(rd, sched):
    """The true variables of a schedule: sched[t] is a list of groups (sets of
    names).  A counter cell holds min(partners so far, s - 1): with groups of
    exactly s that is the number of partners, the only values the clauses
    allow; with a larger group it is one of the values they allow."""
    N, s = rd["N"], rd["s"]
    true = set()
    for t, groups in enumerate(sched):
        grp = {}
        for gi, gset in enumerate(groups):
            for a in gset:
                assert a not in grp, f"player {a} twice in week {t + 1}"
                grp[a] = gi
        assert len(grp) == N, f"week {t + 1} does not hold every player"
        for (a, b), e in rd["pair"][t].items():
            if grp[a] == grp[b]:
                true.add(e)
        for a in range(1, N + 1):
            k = 0
            for j in range(1, N + 1):
                if j != a and grp[j] == grp[a]:
                    k += 1
                true.add(rd["cell"][t][a][j][min(k, s - 1)])
    return true


def count_false(clauses, true):
    bad = 0
    for c in clauses:
        if not any((l > 0) == (abs(l) in true) for l in c):
            bad += 1
    return bad


def schedule_of(rd, true):
    """A model's schedule: per week the classes of the relation "together".
    Returns (sched, problems); problems is a list of what keeps it from being
    a schedule of the encoding's kind at all (the relation is not transitive)."""
    N = rd["N"]
    sched, problems = [], []
    for t in range(rd["w"]):
        par = list(range(N + 1))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        together = [key for key, e in rd["pair"][t].items() if e in true]
        for a, b in together:
            par[find(a)] = find(b)
        groups = defaultdict(set)
        for a in range(1, N + 1):
            groups[find(a)].add(a)
        gl = sorted((sorted(x) for x in groups.values()))
        if sum(choose2(len(x)) for x in gl) != len(together):
            problems.append(f"week {t + 1}: 'together' is not transitive")
        sched.append([set(x) for x in gl])
    return sched, problems


def judge(rd, sched):
    """What a schedule gets wrong for the formula (groups of AT LEAST s, no
    pair twice, the fixed pairs together), the group sizes, and whether it is a
    social golfer schedule g-s-w (every group of exactly s)."""
    s = rd["s"]
    out = []
    sizes = Counter(len(x) for wk in sched for x in wk)
    if min(sizes) < s:
        out.append("groups smaller than s: " + ", ".join(f"{k}: {v}" for k, v in sorted(sizes.items()) if k < s))
    met = Counter()
    for wk in sched:
        for x in wk:
            for a, b in itertools.combinations(sorted(x), 2):
                met[a, b] += 1
    twice = sum(1 for v in met.values() if v > 1)
    if twice:
        out.append(f"{twice} pairs meet more than once")
    for t, a, b in rd["fixed"]:
        if not any(a in x and b in x for x in sched[t]):
            out.append(f"week {t + 1}: {a} and {b} are fixed together and are not")
    return out, sizes, set(sizes) == {s}


class BadModel(Exception):
    """A model file that is no assignment of the formula's variables."""


def read_model(path, nv=None):
    """The assignment of a solver's output (its v lines), or of a file of
    literals: variable -> True or False.  The signs are kept, as
    tools/verify_sat.py keeps them: a variable given both ways or one that is
    not in the formula is refused.  (Codex review round 4: the true variables
    alone let `-1` beside `1` through and took every variable that is not
    given for false.)"""
    val, saw_v, lits = {}, False, []
    with open(path) as f:
        for line in f:
            if line.startswith("v "):
                saw_v = True
                lits += [int(x) for x in line.split()[1:]]
            elif not saw_v and line.strip() and (line[0].isdigit() or line[0] == "-"):
                lits += [int(x) for x in line.split()]
    for x in lits:
        if x == 0:
            continue
        v = abs(x)
        if nv is not None and v > nv:
            raise BadModel(f"variable {v} is not in the formula ({nv} variables)")
        if val.setdefault(v, x > 0) != (x > 0):
            raise BadModel(f"variable {v} is given both values")
    return val


def unsatisfied(clauses, val):
    """How many clauses no given literal satisfies.  A variable that is not
    given satisfies nothing: a partial assignment is a model only when the
    literals it gives satisfy every clause."""
    return sum(1 for c in clauses if not any(val.get(abs(l)) == (l > 0) for l in c))


def write_model(path, nv, true):
    with open(path, "w") as f:
        f.write("s SATISFIABLE\n")
        lits = [v if v in true else -v for v in range(1, nv + 1)]
        for i in range(0, len(lits), 20):
            f.write("v " + " ".join(map(str, lits[i:i + 20])) + "\n")
        f.write("v 0\n")


def show_schedule(sched):
    return "\n".join(f"  week {t + 1}: " + " | ".join(" ".join(map(str, sorted(x))) for x in sorted(wk, key=min))
                     for t, wk in enumerate(sched))


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------

def report(rd, name):
    k = rd["kinds"]
    total = sum(k.values())
    print(f"== {name}: social golfer {rd['g']}-{rd['s']}-{rd['w']}: {rd['N']} players, groups of at least {rd['s']}, {rd['w']} weeks")
    print(f"   variables {rd['nv']}: {sum(len(d) for d in rd['pair'])} pair variables, "
          f"{sum(len(c[a]) for c in rd['cell'] for a in c) * rd['s']} counter variables in "
          f"{sum(len(c[a]) for c in rd['cell'] for a in c)} cells of {rd['s']}")
    print("   clauses by kind: " + ", ".join(f"{x} {k.get(x, 0)}" for x in KINDS) + f"; in all {total}")
    print("   fixed together: " + ", ".join(f"week {t + 1}: {a} and {b}" for t, a, b in rd["fixed"]))


def cmd_read(a):
    for path in a.cnf:
        nv, clauses = read_cnf(path)
        t0 = time.time()
        try:
            rd = read_context(nv, clauses)
        except Refuse as e:
            print(f"== {Path(path).name}: refused: {e}")
            continue
        report(rd, Path(path).name)
        print(f"   every clause has a kind and the kinds built from the roles are the file's {len(clauses)} clauses ({time.time() - t0:.1f} s)")
        if a.json:
            with open(a.json, "w") as f:
                json.dump({"N": rd["N"], "s": rd["s"], "g": rd["g"], "w": rd["w"], "kinds": rd["kinds"],
                           "fixed": rd["fixed"]}, f)


def cmd_gen(a):
    rd, clauses = gen(a.g, a.s, a.w, a.up)
    write_cnf(a.out, rd["nv"], clauses)
    print(f"{a.out}: {rd['nv']} variables, {len(clauses)} clauses")


def same_roles(rd, rd2):
    """Are the reading's roles the generator's?  The reading numbers its weeks
    by their variables, the generator by their names: matched by the variable
    of the pair (1, 2)."""
    where = {d[1, 2]: t for t, d in enumerate(rd["pair"])}
    perm = [where.get(d[1, 2]) for d in rd2["pair"]]
    if None in perm or sorted(perm) != list(range(rd["w"])):
        return False
    return (all(rd["pair"][perm[t]] == rd2["pair"][t] and rd["cell"][perm[t]] == rd2["cell"][t]
                for t in range(rd2["w"]))
            and sorted(rd["fixed"]) == sorted((perm[t], a, b) for t, a, b in rd2["fixed"]))


def cmd_same(a):
    ok = True
    for path in a.cnf:
        nv, clauses = read_cnf(path)
        rd = read_context(nv, clauses)
        have = Counter(frozenset(c) for c in clauses)
        res = []
        for up in (False, True):
            rd2, clauses2 = gen(rd["g"], rd["s"], rd["w"], up)
            res.append((have == Counter(frozenset(c) for c in clauses2), same_roles(rd, rd2),
                        rd2["nv"], len(clauses2)))
        hit = [i for i, r in enumerate(res) if r[0] and r[1]]
        print(f"{Path(path).name}: gen {rd['g']} {rd['s']} {rd['w']}: {res[0][2]} v {nv} variables, "
              f"{res[0][3]} v {len(clauses)} clauses; the same clauses with the same numbers and the "
              f"reading's roles the generator's: " + (("yes, counting " + ("upwards" if hit[0] else "downwards")) if hit else "NO"))
        ok &= bool(hit)
    sys.exit(0 if ok else 1)


def model_verdict(rd, clauses, true):
    """A model against the formula, its schedule, and the schedule written back as
    an assignment: (accepted, the lines to print, the schedule).  Accepted: the
    model and the schedule written back satisfy every clause, and the schedule is
    what the formula asks for.  When every group has exactly s players the counter
    cells are computed by the pairs, so the two assignments must be equal; with a
    larger group a counter is left open where it would pass s - 1 (the encoding has
    no clause there), so a model may differ from the assignment written back in
    counter cells, and that is reported and not held against it."""
    lines = []
    bad = count_false(clauses, true)
    lines.append(f"the model: {len(true)} true variables, {bad} clauses false")
    sched, problems = schedule_of(rd, true)
    wrong, sizes, exact = judge(rd, sched)
    lines.append("the model's schedule: group sizes " + ", ".join(f"{k}: {v}" for k, v in sorted(sizes.items())) + "; "
                 + ("what the formula asks for (groups of at least s, no pair twice, the fixed pairs)"
                    if not (problems or wrong) else "NOT what the formula asks for: " + "; ".join(problems + wrong))
                 + "; " + ("a social golfer schedule (every group of exactly s)" if exact and not (problems or wrong)
                           else "NOT a social golfer schedule"))
    back = assignment(rd, sched)
    bad2 = count_false(clauses, back)
    differ = len(back ^ true)
    lines.append(f"the schedule written back: {bad2} clauses false; {differ} variables differ from the model"
                 + (" (counter cells that a group of more than s players leaves open)" if differ and not exact else ""))
    ok = bad == 0 and bad2 == 0 and not problems and not wrong and (differ == 0 or not exact)
    return ok, lines, sched


def cmd_check(a):
    nv, clauses = read_cnf(a.cnf)
    rd = read_context(nv, clauses)
    report(rd, Path(a.cnf).name)
    try:
        val = read_model(a.model, nv)
    except BadModel as e:
        print(f"the model: refused, {e}")
        sys.exit(1)
    left = unsatisfied(clauses, val)
    print(f"the model as given: {len(val)} of {nv} variables, {left} clauses that no given literal satisfies")
    if left:
        sys.exit(1)
    # (from here a variable that is not given is false: every clause is
    # satisfied already, so that changes nothing)
    ok, lines, sched = model_verdict(rd, clauses, {v for v, b in val.items() if b})
    print("\n".join(lines[:2]))
    if a.show:
        print(show_schedule(sched))
    print(lines[2])
    sys.exit(0 if ok else 1)


def search_input(rd):
    """The schedule search's input: players 0..N-1, slots group * s + position;
    every set of players fixed together in a week gets a group's first slots."""
    N, s, g, w = rd["N"], rd["s"], rd["g"], rd["w"]
    lines = []
    for t in range(w):
        par = list(range(N + 1))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for tt, a, b in rd["fixed"]:
            if tt == t:
                par[find(a)] = find(b)
        sets = defaultdict(list)
        for a in range(1, N + 1):
            sets[find(a)].append(a)
        gi = 0
        for mem in sets.values():
            if len(mem) > 1:
                if len(mem) > s or gi >= g:
                    raise Refuse("players fixed together do not fit the groups")
                for k, a in enumerate(sorted(mem)):
                    lines.append(f"{t} {gi * s + k} {a - 1}")
                gi += 1
    return f"{N} {g} {s} {w}\nfixed {len(lines)}\n" + "".join(l + "\n" for l in lines)


def walk_one(path, seed, seconds, search_args, model_path, core=None, scratch=None):
    if core is not None:
        os.sched_setaffinity(0, {core})   # the reading, the search and the checks on one core
    t0 = time.time()
    nv, clauses = read_cnf(path)
    rd = read_context(nv, clauses)
    t_read = time.time() - t0
    cmd = [str(SEARCH), "-", "--seed", str(seed), "--seconds", str(seconds)] + shlex.split(search_args)
    t1 = time.time()
    res = subprocess.run(cmd, input=search_input(rd), capture_output=True, text=True, timeout=seconds + 120)
    t_search = time.time() - t1
    out = res.stdout.splitlines()
    done = [l for l in out if l.startswith("c done")]
    info = dict(kv.split("=", 1) for kv in done[-1].split()[2:]) if done else {}
    row = {"cnf": Path(path).name, "seed": seed, "read_s": f"{t_read:.2f}",
           "search_s": info.get("t", f"{t_search:.2f}"), "steps": info.get("steps", ""), "best": info.get("best", ""),
           "perturbs": info.get("perturbs", ""), "status": "UNKNOWN", "own_check": "", "verify_sat": "",
           "total_s": ""}
    if res.returncode != 0 or not ({"s SOLVED", "s UNKNOWN"} & set(out)) or not done:
        row["status"] = "FAIL"
        row["own_check"] = f"exit {res.returncode}: " + res.stderr.strip().replace("\n", " ")[-200:]
        return row, res.stdout + res.stderr
    if "s SOLVED" in out:
        k = out.index("s SOLVED")
        N, s = rd["N"], rd["s"]
        slots = [list(map(int, l.split())) for l in out[k + 1:k + 1 + rd["w"]]]
        sched = [[{pl + 1 for pl in wk[gi * s:(gi + 1) * s]} for gi in range(rd["g"])] for wk in slots]
        wrong, _, exact = judge(rd, sched)
        if not exact:
            wrong = wrong + ["a group not of size s"]
        true = assignment(rd, sched)
        bad = count_false(clauses, true)
        row["own_check"] = "ok" if bad == 0 and not wrong else f"{bad} false; " + "; ".join(wrong)
        write_model(model_path, nv, true)
        plain = path
        made = None
        if str(path).endswith(".xz"):   # tools/verify_sat.py reads plain or .gz files
            with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, dir=scratch) as tf:
                made = plain = tf.name
            write_cnf(plain, nv, clauses)
        try:
            v = subprocess.run([sys.executable, str(VERIFY), str(plain), str(model_path)],
                               capture_output=True, text=True)
            row["verify_sat"] = "ok" if v.returncode == 0 else ("FAIL " + (v.stderr + v.stdout).strip()[:200])
        finally:
            if made:
                os.unlink(made)
        row["status"] = "SAT" if bad == 0 and not wrong and v.returncode == 0 else "BAD"
    row["total_s"] = f"{time.time() - t0:.2f}"
    return row, res.stdout


def cmd_walk(a):
    model = a.model or os.path.join(tempfile.gettempdir(), f"golfer_context_{os.getpid()}.model")
    row, log = walk_one(a.cnf, a.seed, a.seconds, a.search_args, model)
    print(log.strip()[-600:])
    print(" ".join(f"{k}={v}" for k, v in row.items()))
    sys.exit(0 if row["status"] in ("SAT", "UNKNOWN") else 1)


def parse_cores(spec):
    cores = []
    for part in spec.split(","):
        if "-" in part:
            lo, hi = part.split("-")
            cores += list(range(int(lo), int(hi) + 1))
        else:
            cores.append(int(part))
    return cores


def job_names(paths):
    """A name for the files and rows of each input, different for different
    files: the file's name, and where two inputs share it, a piece of the hash
    of the whole path too (two suites can hold a file of the same name; Codex
    review round 2: the second walk overwrote the first one's model and log).
    A path given twice is one input."""
    whole = list(dict.fromkeys(os.path.abspath(p) for p in paths))
    shared = Counter(Path(p).name for p in whole)
    return {p: Path(p).name if shared[Path(p).name] == 1
            else f"{Path(p).name}.{hashlib.sha256(p.encode()).hexdigest()[:10]}" for p in whole}


def cmd_run(a):
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    cores = parse_cores(a.cores)
    names = job_names(a.cnf)
    jobs = queue.Queue()
    for path in names:
        for seed in list(dict.fromkeys(int(x) for x in a.seeds.split(","))):
            jobs.put((path, seed))
    rows, lock = [], threading.Lock()

    def worker(core):
        while True:
            try:
                path, seed = jobs.get_nowait()
            except queue.Empty:
                return
            tag = f"{names[path]}.s{seed}"
            # a child process per walk: the affinity is the child's own
            cmd = [sys.executable, __file__, "walk", path, "--seed", str(seed), "--seconds", str(a.seconds),
                   "--model", str(out / f"{tag}.model"), "--search-args", a.search_args]
            res = subprocess.run(["taskset", "-c", str(core)] + cmd, capture_output=True, text=True)
            (out / f"{tag}.log").write_text(res.stdout + res.stderr)
            last = res.stdout.strip().splitlines()[-1] if res.stdout.strip() else ""
            row = dict(kv.split("=", 1) for kv in last.split() if "=" in kv) if last.startswith("cnf=") else \
                {"seed": seed, "status": "FAIL"}
            row.update({"cnf": names[path], "path": path, "core": core})
            with lock:
                rows.append(row)
                print(" ".join(f"{k}={v}" for k, v in row.items()), flush=True)

    threads = [threading.Thread(target=worker, args=(c,)) for c in cores]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    cols = ["cnf", "seed", "status", "search_s", "total_s", "steps", "best", "perturbs", "read_s",
            "own_check", "verify_sat", "core", "path"]
    with open(out / "results.tsv", "w") as f:
        f.write("\t".join(cols) + "\n")
        for r in sorted(rows, key=lambda r: (r["cnf"], int(r["seed"]))):
            f.write("\t".join(str(r.get(c, "")) for c in cols) + "\n")
    print(f"{out / 'results.tsv'}: {sum(r['status'] == 'SAT' for r in rows)} of {len(rows)} with a checked model")


def toy_text():
    rd, clauses = gen(2, 2, 3)
    lines = []
    P = lambda *a: lines.append(" ".join(str(x) for x in a))
    P("The toy: 4 players, 2 groups of 2, 3 weeks (gen 2 2 3):", rd["nv"], "variables,", len(clauses), "clauses.")
    P("Pair variables (week: pair=variable):")
    for t in range(3):
        P(f"  week {t + 1}: " + "  ".join(f"{a}{b}={e}" for (a, b), e in sorted(rd["pair"][t].items())))
    P("Counter cells of week 1, c(1, a, j, .) = [variable of value 0, of value 1]:")
    for a in range(1, 5):
        P(f"  player {a}: " + "  ".join(f"j={j}: {rd['cell'][0][a][j]}" for j in range(1, 5)))
    kinds = Counter(k for k, _ in clauses_of(rd))
    P("Clauses by kind:", ", ".join(f"{k} {kinds[k]}" for k in KINDS if kinds[k]))
    rd2 = read_context(rd["nv"], clauses)
    assert rd2["pair"] == rd["pair"] and rd2["cell"] == rd["cell"] and rd2["fixed"] == rd["fixed"]
    P("The reading (by meaning, numbers not used) gives these roles back: yes")
    P("Fixed together:", ", ".join(f"week {t + 1}: {a} and {b}" for t, a, b in rd["fixed"]))
    # every schedule with groups of two: 3 weeks, each one of the 3 ways to pair 4 players
    ways = [[{1, 2}, {3, 4}], [{1, 3}, {2, 4}], [{1, 4}, {2, 3}]]
    P("Every schedule with groups of exactly two (3 * 3 * 3), and the clauses it makes false:")
    models = 0
    for combo in itertools.product(range(3), repeat=3):
        sched = [ways[i] for i in combo]
        true = assignment(rd, sched)
        falses = Counter(k for k, c in clauses_of(rd) if not any((l > 0) == (abs(l) in true) for l in c))
        txt = "; ".join("|".join("".join(map(str, sorted(x))) for x in wk) for wk in sched)
        if not falses:
            models += 1
            P(f"  {txt}: none, a model")
        elif combo in ((0, 0, 1), (2, 1, 1), (2, 0, 0), (0, 1, 2)):
            P(f"  {txt}: " + ", ".join(f"{k} {v}" for k, v in falses.items()))
    P(f"  ... {models} of the 27 are models (the others are listed in part)")
    return "\n".join(lines), rd, clauses


def cmd_toy(a):
    text, rd, clauses = toy_text()
    print(text)
    if a.out:
        write_cnf(a.out, rd["nv"], clauses)
        print("written:", a.out)


def cmd_selftest(a):
    # 1. the toy: one model among the exact schedules, the reading gives the roles back
    text, rd, clauses = toy_text()
    assert "1 of the 27 are models" in text, text
    sched = [[{1, 4}, {2, 3}], [{2, 4}, {1, 3}], [{3, 4}, {1, 2}]]
    true = assignment(rd, sched)
    assert count_false(clauses, true) == 0
    s2, problems = schedule_of(rd, true)
    assert not problems and judge(rd, s2)[0] == [] and judge(rd, s2)[2] and assignment(rd, s2) == true
    # 2. a larger group is a model too: 2-2-1, all four players in one group
    rd1, cl1 = gen(2, 2, 1)
    big = assignment(rd1, [[{1, 2, 3, 4}]])
    assert count_false(cl1, big) == 0, "a group of four should satisfy the 2-2-1 formula"
    wrong, sizes, exact = judge(rd1, schedule_of(rd1, big)[0])
    assert sizes == Counter({4: 1}) and not wrong and not exact
    assert model_verdict(rd1, cl1, big)[0]
    # ... with a counter that is left open there set the other way: player 1 has
    # two partners among players 1 to 3, and the cell may say 0 as well as 1
    # (found by the Codex review: such a model had been turned down)
    zero, one = rd1["cell"][0][1][3][0], rd1["cell"][0][1][3][1]
    assert one in big and zero not in big
    other = (big - {one}) | {zero}
    assert count_false(cl1, other) == 0, "the other value of an open counter cell is a model too"
    ok, lines, _ = model_verdict(rd1, cl1, other)
    assert ok and "2 variables differ" in lines[2], lines
    # an exact schedule's counters are computed: a model that differs there is no model
    moved = next(v for v in rd["cell"][0][1][2] if v in true)
    bad_exact = (true - {moved}) | {next(v for v in rd["cell"][0][1][2] if v != moved)}
    assert not model_verdict(rd, clauses, bad_exact)[0]
    # ... and a group that is too small is not: player alone
    for small in ([[{1, 4}, {2}, {3}]],):
        assert count_false(cl1, assignment(rd1, small)) > 0
    # 3. the generator and the reading agree on other sizes
    for g, s, w in ((3, 2, 2), (2, 3, 2), (3, 3, 2), (4, 3, 3)):
        r, cl = gen(g, s, w)
        r2 = read_context(r["nv"], cl)
        assert (r2["pair"], r2["cell"], r2["fixed"]) == (r["pair"], r["cell"], r["fixed"]), (g, s, w)
        assert (r2["g"], r2["s"], r2["w"]) == (g, s, w)
    # 4. broken files are refused: a clause dropped, a clause added, a literal flipped
    r, cl = gen(3, 2, 2)
    kinds = [k for k, _ in clauses_of(r)]
    order = [c for k in GEN_ORDER for kk, c in clauses_of(r) if kk == k]
    assert Counter(map(frozenset, order)) == Counter(map(frozenset, cl))
    refused = 0
    tried = 0
    for kind in GEN_ORDER:
        i = next(i for i, (k, _) in enumerate(clauses_of(r)) if k == kind)
        base = [c for _, c in clauses_of(r)]
        for variant in ("drop", "flip", "dup"):
            cl2 = [list(c) for c in base]
            if variant == "drop":
                del cl2[i]
            elif variant == "flip":
                cl2[i][0] = -cl2[i][0]
            else:
                cl2.append(list(cl2[i]))
            # the units on pair variables are taken as found (they are what the
            # encoding fixes, not part of its form): a file with one less, or
            # with one twice, is still read, with that list of fixed pairs
            still_read = kind == "fixed" and variant in ("drop", "dup")
            tried += 1
            try:
                r2 = read_context(r["nv"], cl2)
                assert still_read, (kind, variant)
                assert len(r2["fixed"]) == (1 if variant == "drop" else 3)
            except Refuse:
                assert not still_read, (kind, variant)
                refused += 1
    assert refused == tried - 2, f"{refused} of {tried} broken files refused"
    assert len(set(kinds)) == len(GEN_ORDER)
    # 4b. a model file keeps its signs (Codex review round 4): the toy's model
    #     as a solver prints it is taken; with `-1` beside `1` it is refused;
    #     its positive literals alone leave clauses that nothing satisfies
    with tempfile.TemporaryDirectory() as tmp:
        full = os.path.join(tmp, "full.model")
        write_model(full, rd["nv"], true)
        val = read_model(full, rd["nv"])
        assert len(val) == rd["nv"] and unsatisfied(clauses, val) == 0 and {v for v, b in val.items() if b} == true
        both = os.path.join(tmp, "both.model")
        one = min(true)
        with open(both, "w") as f:
            f.write(open(full).read() + f"v -{one} 0\n")
        try:
            read_model(both, rd["nv"])
            raise AssertionError("a variable given both values was taken")
        except BadModel:
            pass
        beyond = os.path.join(tmp, "beyond.model")
        with open(beyond, "w") as f:
            f.write(open(full).read() + f"v {rd['nv'] + 1} 0\n")
        try:
            read_model(beyond, rd["nv"])
            raise AssertionError("a variable that is not in the formula was taken")
        except BadModel:
            pass
        some = os.path.join(tmp, "positive.model")
        with open(some, "w") as f:
            f.write("v " + " ".join(str(v) for v in sorted(true)) + " 0\n")
        part = read_model(some, rd["nv"])
        assert len(part) == len(true) and unsatisfied(clauses, part) > 0
        toy = os.path.join(tmp, "toy.cnf")
        write_cnf(toy, rd["nv"], clauses)
        codes = {}
        for name, path in (("full", full), ("both", both), ("positive", some)):
            mine = subprocess.run([sys.executable, __file__, "check", toy, path], capture_output=True, text=True).returncode
            theirs = subprocess.run([sys.executable, str(VERIFY), toy, path], capture_output=True, text=True).returncode
            codes[name] = (mine == 0, theirs == 0)
        assert codes == {"full": (True, True), "both": (False, False), "positive": (False, False)}, codes
    # 5. a batch names its files by input: two files of one name in two folders
    #    keep a model and a log each, and a path given twice is one input
    names = job_names(["/a/in.cnf", "/b/in.cnf", "/b/other.cnf", "/b/../b/in.cnf"])
    assert len(names) == 3 and len(set(names.values())) == 3 and names["/b/other.cnf"] == "other.cnf", names
    batch = "skipped (tools/golfer-swap is not built)"
    if SEARCH.exists():
        with tempfile.TemporaryDirectory() as tmp:
            sizes = {"a": (3, 2, 2), "b": (3, 3, 2)}
            for d, (g, sz, w) in sizes.items():
                os.mkdir(os.path.join(tmp, d))
                rdd, cld = gen(g, sz, w)
                write_cnf(os.path.join(tmp, d, "in.cnf"), rdd["nv"], cld)
            out = os.path.join(tmp, "out")
            cmd = [sys.executable, __file__, "run", "--out", out, "--seeds", "0", "--seconds", "20",
                   "--cores", ",".join(str(c) for c in sorted(os.sched_getaffinity(0))[:2]),
                   "--search-args", "--cost clause --select clause --noise 50"]
            cmd += ["--cnf"] + [os.path.join(tmp, d, "in.cnf") for d in sizes]
            res = subprocess.run(cmd, capture_output=True, text=True)
            rows = [l.split("\t") for l in open(os.path.join(out, "results.tsv")).read().splitlines()[1:]]
            assert len(rows) == 2 and all(r[2] == "SAT" for r in rows), res.stdout + res.stderr
            models = sorted(f for f in os.listdir(out) if f.endswith(".model"))
            assert len(models) == 2 and len(set(r[0] for r in rows)) == 2, models
            for d, (g, sz, w) in sizes.items():
                # each model is the model of its own formula: its variables say so
                nvd = gen(g, sz, w)[0]["nv"]
                mine = [f for f in models if f.startswith(job_names([os.path.join(tmp, x, "in.cnf") for x in sizes])[os.path.join(tmp, d, "in.cnf")])]
                assert len(mine) == 1 and len(read_model(os.path.join(out, mine[0]), nvd)) == nvd
                v = subprocess.run([sys.executable, str(VERIFY), os.path.join(tmp, d, "in.cnf"), os.path.join(out, mine[0])],
                                   capture_output=True, text=True)
                assert v.returncode == 0, (d, v.stdout + v.stderr)
        batch = "two files of one name keep a checked model each"
    print(f"selftest ok: the toy, a larger group as a model, 4 more sizes read back, "
          f"{refused} of {tried} broken files refused (the other 2: a fixed pair less, a fixed pair twice); "
          f"a model file with a variable both ways, or with its positive literals alone, refused as "
          f"tools/verify_sat.py refuses it; a batch: {batch}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("read")
    p.add_argument("cnf", nargs="+")
    p.add_argument("--json")
    p.set_defaults(fn=cmd_read)
    p = sub.add_parser("gen")
    p.add_argument("g", type=int)
    p.add_argument("s", type=int)
    p.add_argument("w", type=int)
    p.add_argument("out")
    p.add_argument("--up", action="store_true", help="count the variables upwards from 1")
    p.set_defaults(fn=cmd_gen)
    p = sub.add_parser("same")
    p.add_argument("cnf", nargs="+")
    p.set_defaults(fn=cmd_same)
    p = sub.add_parser("check")
    p.add_argument("cnf")
    p.add_argument("model")
    p.add_argument("--show", action="store_true")
    p.set_defaults(fn=cmd_check)
    p = sub.add_parser("walk")
    p.add_argument("cnf")
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--seconds", type=float, default=60)
    p.add_argument("--model")
    p.add_argument("--search-args", default="--cost clause")
    p.set_defaults(fn=cmd_walk)
    p = sub.add_parser("run")
    p.add_argument("--out", required=True)
    p.add_argument("--cnf", nargs="+", required=True)
    p.add_argument("--seeds", default="0,1,2")
    p.add_argument("--seconds", type=float, default=1800)
    p.add_argument("--cores", required=True)
    p.add_argument("--search-args", default="--cost clause")
    p.set_defaults(fn=cmd_run)
    p = sub.add_parser("toy")
    p.add_argument("--out")
    p.set_defaults(fn=cmd_toy)
    p = sub.add_parser("selftest")
    p.set_defaults(fn=cmd_selftest)
    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()
