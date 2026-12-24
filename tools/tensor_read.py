#!/usr/bin/env python3
"""The tensor rank pass's reading, as a tool (bead SAT-playground-d96.53; solver README, "The
tensor rank pass"; the pass is solver/13-kissat-rs/src/structtensor.rs, option `structtensor`).

A formula of the form asks whether a constant tensor T over GF(2), a table of bits T(i, j, k),
is a sum of t rank-one tensors:

    T(i, j, k) = a(i,1) b(j,1) c(k,1) xor ... xor a(i,t) b(j,t) c(k,t)

with a variable for every a(i,l), b(j,l) and c(k,l) (the factor variables: three classes, t
terms).  The tool reads a CNF that way by meaning, with the pass's rules, written a second
time in another language and with other data structures, so that the two can be held against
each other (`check`).  No variable number and no place of a clause in the file is used for
anything but naming.

  product   p <-> (x and y and z): one clause of four literals (p, -x, -y, -z) and the three
            clauses (-p, x), (-p, y), (-p, z); -p is in exactly three two-literal clauses
  gate      four clauses of three literals over one set of three variables, all with an even
            or all with an odd number of negations: v1 xor v2 xor v3 = c; a gate holds a
            product
  equation  gates joined through the variables that are no products (each is in exactly two
            gates; a product is in exactly one): the XOR of its t products is a constant
  term      the factor variables fall into t groups that share no product; every equation has
            one product of each group
  classes   in the first group every product has one variable of each of three classes
  match     every other group's variable stands for the one variable of the first group that
            is in the first group's product of every equation the variable is in
  tensor    an equation is then one triple of the first group's variables, with its constant

The rank test: a flattening is the tensor as a matrix, with the indices of one class as the
columns and the pairs of the other two as the rows.  In a model it is a sum of t matrices of
rank one, so no part of it has rank above t.  The core is the equations of t + 1 linearly
independent columns and of every row that is not zero on one of them, as a set of clauses of
the file: every clause whose variables are all variables of those equations.

    tensor_read.py read FILE
        the reading, the three flattenings' ranks and the core the pass would choose
    tensor_read.py core FILE OUT [--rule light|few|dense] [--cols N] [--sub A] [--zero] [--dense]
        write a core.  --rule light (the pass's): the lightest linearly independent columns
        (the fewest ones), ties by the column's number; few: the column that brings the fewest
        new factor indices, then the most rows; dense: the most equations a new factor index.
        --cols N columns in place of t + 1; --sub A only the rows of the first A indices of the
        rows' first class; --zero also the rows that are zero on the chosen columns; --dense
        numbers the core's variables 1..k in the order of their own numbers (as the pass's
        helper solver sees them)
    tensor_read.py gen KIND ARGS... T OUT
        write a formula of the form, as the tests' toys are written (tests/structtensor.rs):
        the factor variables first (class by class, index by index, term by term), then each
        triple's products and chain variables.  T >= 3 terms.  KIND:
          poly N        polynomial multiplication, N x N x (2N - 1): T(i, j, k) = [i + j == k]
          polytri C     the part of it with i + j <= C - 1 and k <= C - 1 (not a whole tensor:
                        the reader says `partial`; it is the shape of a core)
          look A B      A x B x (A * B): T(i, j, k) = [k == i * B + j]   (rank A * B)
          ident D       D x 2 x D: T(i, j, k) = [i == k]
          matmul N      N x N matrix multiplication, N^2 x N^2 x N^2
          rand A B C S  a random tensor, seed S
    tensor_read.py shuffle IN OUT SEED [--flip]
        a copy with the variables renamed, the clauses in another order and the literals of
        each clause too; --flip negates a random half of the variables everywhere
    tensor_read.py check FILE SOLVER [SOLVER OPTIONS...]
        run SOLVER --structtensor=1 --conflicts=0 [OPTIONS] FILE and hold the pass's line
        against this reading: read or declined, the terms, the sizes of the three classes, the
        rank, and the core's class of columns and its columns, rows, equations, clauses and
        variables.  The tool names the classes and the indices as the pass does (the classes
        by the three variables of the first equation's first product, in the order of their
        numbers; the indices as the equations bring them), so where two flattenings need
        equally many rows both take the same one.  Exit code 1 when they differ, and 2
        when the pass ended before its result (its work limit, memory, a stop), so that
        some of this could not be compared.

FILE may be packed with xz.  On a file of 12.5 million clauses `check` takes a minute and a
half (20 s of it the solver's run) and 3.5 GB of memory.
"""
import lzma
import re
import random
import subprocess
import sys
from collections import defaultdict


NUMBER = re.compile(rb"-?[0-9]+")


def clauses_of(path):
    """The clauses of a DIMACS file, one list of literals each, as the solver reads them
    (kissat's rules, as in tools/proof_gate.py): a clause ends at its 0 and not at the end of
    a line, so a line may hold several clauses or a part of one; a `c` where a token starts
    makes the rest of the line a comment, wherever it stands on the line and even right
    after a number; the `p cnf` line is the header."""
    op = lzma.open if path.endswith(".xz") else open
    c = []
    with op(path, "rb") as fh:
        for line in fh:
            tokens = line.split()
            if not tokens or tokens[0][:1] in (b"c", b"p"):
                continue
            try:
                lits = [int(x) for x in tokens]
            except ValueError:
                # the careful way, for a line with a comment behind its literals
                lits = []
                for x in tokens:
                    m = NUMBER.match(x)
                    if m:
                        lits.append(int(m.group()))
                    if not m or m.end() < len(x):
                        if x[m.end() if m else 0:][:1] != b"c":
                            raise SystemExit(f"{path}: not a literal: {x.decode('latin-1')}")
                        break
            for l in lits:
                if l:
                    c.append(l)
                else:
                    yield c
                    c = []
    if c:
        raise SystemExit(f"{path}: the last clause has no 0")


def by_variable(l):
    """The order of the pass's literal codes: by the variable, the positive literal first."""
    return (abs(l), l < 0)


def parse(path):
    """The clauses by length, and the largest variable."""
    bins, terns, quads, other = [], [], [], 0
    nv = 0
    for c in clauses_of(path):
        c = tuple(c)
        n = len(c)
        if n == 2:
            bins.append(c)
        elif n == 3:
            terns.append(c)
        elif n == 4:
            quads.append(c)
        else:
            other += 1
        for l in c:
            if abs(l) > nv:
                nv = abs(l)
    return nv, bins, terns, quads, other


class NotRead(Exception):
    """The file is not of the form; the argument is where the reading stopped, under the
    pass's name for it (a file that fails two tests can stop at another one in the pass,
    which makes its tests in another order)."""


def read(path, say=print):
    nv, bins, terns, quads, other = parse(path)
    say(f"variables {nv}  clauses of two {len(bins)}  three {len(terns)}  four {len(quads)}  other {other}")
    # the lengths and the counts: P products, G gates, an equation has t products and t - 2 gates
    if other:
        raise NotRead("lengths")
    p, g = len(quads), len(terns) // 4
    if not quads or not terns or len(terns) % 4 or len(bins) != 3 * p or p <= g or (p - g) % 2:
        raise NotRead("counts")
    e = (p - g) // 2
    if p % e or p // e < 3:
        raise NotRead("counts")
    t = p // e
    # products
    cnt = defaultdict(int)
    for a, b in bins:
        cnt[a] += 1
        cnt[b] += 1
    partners = defaultdict(list)
    for a, b in bins:
        if cnt[a] == 3:
            partners[a].append(b)
        if cnt[b] == 3:
            partners[b].append(a)
    prod = {}      # product variable -> (the sign of its literal, the three factor literals)
    for q in quads:
        if len(set(abs(x) for x in q)) != 4:
            raise NotRead("product")
        found = None
        for o in q:
            if cnt.get(-o, 0) != 3:
                continue
            want = sorted((-x for x in q if x != o), key=by_variable)
            if sorted(partners[-o], key=by_variable) == want:
                if found is not None:
                    raise NotRead("product-two-outputs")
                found = (o, tuple(want))
        if found is None:
            raise NotRead("product")
        o, ins = found
        if abs(o) in prod:
            raise NotRead("product-twice")
        prod[abs(o)] = (1 if o > 0 else -1, ins)
    del partners, cnt
    sign = {}      # factor variable -> the sign it has in every product
    for v, (s, ins) in prod.items():
        for x in ins:
            if abs(x) in prod:
                raise NotRead("product-of-product")
            if sign.setdefault(abs(x), x > 0) != (x > 0):
                raise NotRead("factor-both-signs")
    # gates
    groups = defaultdict(list)
    for c in terns:
        groups[frozenset(abs(l) for l in c)].append(c)
    gates = []     # (variables, constant)
    for vs, cs in groups.items():
        if len(vs) != 3 or len(cs) != 4:
            raise NotRead("gate")
        if any(v in sign for v in vs):
            raise NotRead("factor-in-gate")
        if not any(v in prod for v in vs):
            raise NotRead("gate-no-product")
        par = {sum(1 for l in c if l < 0) % 2 for c in cs}
        pats = {tuple(sorted((abs(l), l < 0) for l in c)) for c in cs}
        if len(pats) != 4:
            raise NotRead("gate")
        if len(par) != 1:
            raise NotRead("gate-parity")
        # clauses with an even number of negations forbid the values with an even number
        # of ones: the three variables' XOR is 1
        gates.append((tuple(sorted(vs)), 1 - par.pop()))
    del groups
    if len(gates) != g:
        raise NotRead("gate")
    # equations: gates joined through the variables that are no products
    parent = list(range(len(gates)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    first = {}
    uses = defaultdict(int)
    for k, (vs, c) in enumerate(gates):
        for v in vs:
            uses[v] += 1
            if v in prod:
                continue
            if v in first:
                parent[find(k)] = find(first[v])
            else:
                first[v] = k
    for v, n in uses.items():
        if v in prod:
            if n != 1:
                raise NotRead("gate")
        elif n != 2:
            raise NotRead("gate-uses")
    if len(uses.keys() & prod.keys()) != len(prod):
        raise NotRead("product-in-no-gate")
    eq_of = {}
    eqs = []       # [products, constant]
    for k, (vs, c) in enumerate(gates):
        r = find(k)
        if r not in eq_of:
            eq_of[r] = len(eqs)
            eqs.append([[], 0])
        eq = eqs[eq_of[r]]
        eq[1] ^= c
        for v in vs:
            if v in prod:
                eq[0].append(v)
                # the product is the literal, the gate reads the variable
                if prod[v][0] < 0:
                    eq[1] ^= 1
    if len(eqs) != e:
        raise NotRead("equations")
    if any(len(eq[0]) != t for eq in eqs):
        raise NotRead("terms")
    # terms: the groups of factor variables that share no product, numbered by the first
    # equation's products
    fpar = {v: v for v in sign}

    def ffind(x):
        while fpar[x] != x:
            fpar[x] = fpar[fpar[x]]
            x = fpar[x]
        return x
    for v, (s, ins) in prod.items():
        a, b, c = (abs(x) for x in ins)
        fpar[ffind(b)] = ffind(a)
        fpar[ffind(c)] = ffind(a)
    term_of = {}
    for pv in eqs[0][0]:
        r = ffind(abs(prod[pv][1][0]))
        if r in term_of:
            raise NotRead("term-twice")
        term_of[r] = len(term_of)

    def term(pv):
        return term_of.get(ffind(abs(prod[pv][1][0])))
    ref = []       # equation -> its product of the first term
    for eq in eqs:
        seen = set()
        for pv in eq[0]:
            l = term(pv)
            if l is None:
                raise NotRead("term-count")
            if l in seen:
                raise NotRead("term-twice")
            seen.add(l)
            if l == 0:
                ref.append(pv)
    # classes: three colours in the first term, from the first equation's product
    of_factor = defaultdict(list)       # factor variable of the first term -> its equations
    for i, pv in enumerate(ref):
        for x in prod[pv][1]:
            of_factor[abs(x)].append(i)
    colour = {}
    start = [abs(x) for x in prod[ref[0]][1]]
    for k, x in enumerate(start):
        colour[x] = k
    stack = list(start)
    while stack:
        x = stack.pop()
        for i in of_factor[x]:
            vs = [abs(y) for y in prod[ref[i]][1]]
            blank = [y for y in vs if y not in colour]
            used = [colour[y] for y in vs if y in colour]
            if len(set(used)) != len(used):
                raise NotRead("classes")
            if len(blank) == 1:
                colour[blank[0]] = ({0, 1, 2} - set(used)).pop()
                stack.append(blank[0])
    names = [{}, {}, {}]
    for pv in ref:
        cs = []
        for x in prod[pv][1]:
            if abs(x) not in colour:
                raise NotRead("classes-open")
            cs.append(colour[abs(x)])
        if len(set(cs)) != 3:
            raise NotRead("classes")
        for x in prod[pv][1]:
            names[colour[abs(x)]].setdefault(abs(x), len(names[colour[abs(x)]]))
    dims = tuple(len(n) for n in names)
    if len(colour) != sum(dims):
        raise NotRead("classes-open")
    if min(dims) < 2:
        raise NotRead("thin")
    if dims[0] * dims[1] * dims[2] != e or len(sign) != t * sum(dims):
        raise NotRead("partial")
    # the tensor: an equation is a triple of the first term's variables
    T = {}
    eq_index = {}
    for i, pv in enumerate(ref):
        tri = [0, 0, 0]
        for x in prod[pv][1]:
            tri[colour[abs(x)]] = names[colour[abs(x)]][abs(x)]
        tri = tuple(tri)
        if tri in T:
            raise NotRead("triple-twice")
        T[tri] = eqs[i][1]
        eq_index[tri] = i
    # the other terms: a variable stands for the one variable of the first term that is in
    # the first term's product of every equation it is in
    cand = {}
    for i, eq in enumerate(eqs):
        reference = {abs(x) for x in prod[ref[i]][1]}
        for pv in eq[0]:
            if pv == ref[i]:
                continue
            for x in prod[pv][1]:
                if abs(x) in cand:
                    cand[abs(x)] &= reference
                else:
                    cand[abs(x)] = set(reference)
    phi = {}
    taken = set()
    for v in sign:
        l = term_of[ffind(v)]
        if l == 0:
            phi[v] = v
        elif len(cand.get(v, ())) == 1:
            phi[v] = next(iter(cand[v]))
        else:
            raise NotRead("match")
        if (l, phi[v]) in taken:
            raise NotRead("match")
        taken.add((l, phi[v]))
    # (what the two tests above give, tested outright: every product is the first term's
    # product of its equation with the variables exchanged)
    for i, eq in enumerate(eqs):
        want = sorted(abs(x) for x in prod[ref[i]][1])
        for pv in eq[0]:
            if sorted(phi[abs(x)] for x in prod[pv][1]) != want:
                raise NotRead("match")
    say(f"products {len(prod)}  gates {len(gates)}  equations {len(eqs)}  terms {t}  "
        f"dims {dims[0]}x{dims[1]}x{dims[2]}  ones {sum(T.values())}")
    return dict(nv=nv, prod=prod, gates=gates, eqs=eqs, t=t, dims=dims, T=T, eq_index=eq_index,
                sign=sign, path=path)


def rank(rows):
    """Rank over GF(2) of rows given as integers."""
    basis = []
    for r in rows:
        for b in basis:
            r = min(r, r ^ b)
        if r:
            basis.append(r)
    return len(basis)


def flatten(R, axis):
    """The flattening whose columns are the indices of class `axis`: its rows that are not
    zero, by the pair of the other two indices, as bit masks over the columns."""
    others = [a for a in range(3) if a != axis]
    rows = {}
    for tri, c in R["T"].items():
        if c:
            key = (tri[others[0]], tri[others[1]])
            rows[key] = rows.get(key, 0) | (1 << tri[axis])
    return rows, others


def choose(R, rule="light", cols=None):
    """The core's columns and rows: (rows, axis, columns, the rows' pairs, the other two
    classes) for the flattening that needs the fewest rows, or None when no flattening has
    `cols` (t + 1) linearly independent columns."""
    t = R["t"]
    cols = cols or t + 1
    best = None
    for axis in range(3):
        rows, others = flatten(R, axis)
        ncol = R["dims"][axis]
        colrows = [[k for k, m in rows.items() if m >> c & 1] for c in range(ncol)]
        rowid = {k: i for i, k in enumerate(sorted(rows))}
        chosen, basis = [], []
        used = [set(), set()]

        def reduced(c):
            v = 0
            for k in colrows[c]:
                v |= 1 << rowid[k]
            for b in basis:
                v = min(v, v ^ b)
            return v
        while len(chosen) < cols:
            pick = None
            for c in range(ncol):
                if c in chosen or not colrows[c]:
                    continue
                v = reduced(c)
                if not v:
                    continue
                new = len({k[0] for k in colrows[c]} - used[0]) + len({k[1] for k in colrows[c]} - used[1]) + 1
                if rule == "dense":
                    key = (-len(colrows[c]) / new, new, c)
                elif rule == "few":
                    key = (new, -len(colrows[c]), c)
                else:
                    key = (len(colrows[c]), c)
                if pick is None or key < pick[0]:
                    pick = (key, c, v)
            if pick is None:
                break
            _, c, v = pick
            chosen.append(c)
            basis.append(v)
            for k in colrows[c]:
                used[0].add(k[0])
                used[1].add(k[1])
        if len(chosen) < max(cols, t + 1):
            continue
        mask = sum(1 << c for c in chosen)
        sel = sorted(k for k, m in rows.items() if m & mask)
        if best is None or len(sel) < best[0]:
            best = (len(sel), axis, chosen, sel, others)
    return best


def core(R, rule="light", cols=None, zero=False, sub=None):
    """The equations of the core: (axis, columns, rows, equations) or None."""
    got = choose(R, rule, cols)
    if got is None:
        return None
    n, axis, chosen, sel, others = got
    if sub is not None:
        firsts = []
        for k in sel:
            if k[0] not in firsts:
                firsts.append(k[0])
        keep = set(firsts[:sub])
        sel = [k for k in sel if k[0] in keep]
    if zero:
        a = sorted({k[0] for k in sel})
        b = sorted({k[1] for k in sel})
        sel = [(x, y) for x in a for y in b]
    eqs = []
    for k in sel:
        for c in chosen:
            tri = [0, 0, 0]
            tri[others[0]], tri[others[1]], tri[axis] = k[0], k[1], c
            eqs.append(R["eq_index"][tuple(tri)])
    return axis, chosen, sel, eqs


def core_vars(R, eqs):
    """The variables of the chosen equations: their products, the products' factor variables,
    and their gates' variables."""
    prod, gates = R["prod"], R["gates"]
    marked = set()
    for i in eqs:
        for pv in R["eqs"][i][0]:
            marked.add(pv)
            for x in prod[pv][1]:
                marked.add(abs(x))
    # a gate with a product of a chosen equation is a gate of that equation; so are the
    # gates joined to it through a chain variable
    grow = True
    while grow:
        grow = False
        for vs, c in gates:
            if any(v in marked for v in vs) and not all(v in marked for v in vs):
                for v in vs:
                    if v not in marked:
                        marked.add(v)
                        grow = True
    return marked


def core_clauses(R, marked):
    """Every clause of the file whose variables are all marked, in the file's order."""
    return [c for c in clauses_of(R["path"]) if all(abs(l) in marked for l in c)]


def write_cnf(path, nv, clauses):
    with open(path, "w") as fh:
        fh.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            fh.write(" ".join(map(str, c)) + " 0\n")


# ---------------------------------------------------------------------------------------------

def tensor_of(kind, args):
    """(dims, the triples kept or None for all, the bit of a triple)."""
    if kind == "poly":
        n = int(args[0])
        return (n, n, 2 * n - 1), None, lambda i, j, k: int(i + j == k)
    if kind == "polytri":
        c = int(args[0])
        return (c, c, c), (lambda i, j, k: i + j <= c - 1), lambda i, j, k: int(i + j == k)
    if kind == "ident":
        d = int(args[0])
        return (d, 2, d), None, lambda i, j, k: int(i == k)
    if kind == "look":
        a, b = int(args[0]), int(args[1])
        return (a, b, a * b), None, lambda i, j, k: int(k == i * b + j)
    if kind == "matmul":
        n = int(args[0])
        # i = (r, s), j = (s', u), k = (r', u'): 1 when s == s', r == r' and u == u'
        return (n * n, n * n, n * n), None, lambda i, j, k: int(i % n == j // n and i // n == k // n and j % n == k % n)
    if kind == "rand":
        a, b, c, s = (int(x) for x in args[:4])
        rng = random.Random(s)
        bits = {(i, j, k): rng.randrange(2) for i in range(a) for j in range(b) for k in range(c)}
        return (a, b, c), None, lambda i, j, k: bits[(i, j, k)]
    raise SystemExit("unknown kind " + kind)


KINDS = {"poly": 1, "polytri": 1, "ident": 1, "look": 2, "matmul": 1, "rand": 4}


def xor3(x, y, z, c):
    """x xor y xor z = c as four clauses (the order of the tests' generator)."""
    out = []
    for mask in range(8):
        # the clause with these negations forbids the values with as many ones as it has
        # negations
        if bin(mask).count("1") % 2 != c:
            out.append(tuple(-v if mask >> k & 1 else v for k, v in enumerate((x, y, z))))
    return out


def formula(dims, keep, bit, t):
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv
    fac = [[[new() for _ in range(t)] for _ in range(d)] for d in dims]
    clauses = []
    for i in range(dims[0]):
        for j in range(dims[1]):
            for k in range(dims[2]):
                if keep is not None and not keep(i, j, k):
                    continue
                ps = []
                for l in range(t):
                    p = new()
                    x, y, z = fac[0][i][l], fac[1][j][l], fac[2][k][l]
                    clauses += [(-p, x), (-p, y), (-p, z), (p, -x, -y, -z)]
                    ps.append(p)
                # the chain: ps[0] xor ps[1] = x1, x1 xor ps[2] = x2, ...; the last gate
                # carries the constant
                cur = ps[0]
                for l in range(1, t - 2):
                    nxt = new()
                    clauses += xor3(cur, ps[l], nxt, 0)
                    cur = nxt
                clauses += xor3(cur, ps[t - 2], ps[t - 1], bit(i, j, k))
    return nv, clauses


def shuffle(src, dst, seed, flip):
    rng = random.Random(seed)
    nv = 0
    clauses = []
    for c in clauses_of(src):
        clauses.append(c)
        for l in c:
            nv = max(nv, abs(l))
    perm = list(range(1, nv + 1))
    rng.shuffle(perm)
    sign = [1] * (nv + 1)
    if flip:
        for v in range(1, nv + 1):
            if rng.random() < 0.5:
                sign[v] = -1
    rng.shuffle(clauses)
    out = []
    for c in clauses:
        d = [perm[abs(l) - 1] * sign[abs(l)] * (1 if l > 0 else -1) for l in c]
        rng.shuffle(d)
        out.append(d)
    write_cnf(dst, nv, out)
    return nv, len(out)


# ---------------------------------------------------------------------------------------------

def summary(path, say=print):
    """The reading as the fields of the pass's line: a dict with `status` (`not-a-tensor`,
    `rank-within-bound` or `core`) and what goes with it."""
    try:
        R = read(path, say)
    except NotRead as e:
        say(f"not read: {e}")
        return dict(status="not-a-tensor", at=str(e)), None
    t = R["t"]
    ranks = []
    for axis in range(3):
        rows, others = flatten(R, axis)
        ncol = R["dims"][axis]
        weights = sorted(sum(1 for m in rows.values() if m >> c & 1) for c in range(ncol))
        ranks.append(rank(rows.values()))
        say(f"flattening with the columns of class {axis}: {ncol} columns, {len(rows)} rows that are not zero, "
            f"rank {ranks[-1]} (terms: {t}); column weights {weights[:8]}{'...' if len(weights) > 8 else ''}")
    out = dict(terms=t, dims=R["dims"])
    got = core(R)
    if got is None:
        say(f"no flattening has rank above {t}: the bound says nothing")
        out.update(status="rank-within-bound", rank=max(ranks))
        return out, R
    axis, chosen, sel, eqs = got
    marked = core_vars(R, eqs)
    clauses = len(eqs) * 8 * (t - 1)
    say(f"core: columns {chosen} of class {axis}, {len(sel)} rows, {len(eqs)} equations, "
        f"{clauses} clauses, {len(marked)} variables")
    out.update(status="core", axis=axis, columns=len(chosen), rows=len(sel), equations=len(eqs),
               clauses=clauses, vars=len(marked))
    return out, R


# The statuses of the pass's line that say it ended before its result: there is then nothing,
# or not everything, to hold against the tool's reading.
ENDED_EARLY = ("limit", "no-room", "stopped", "size", "overflow", "skipped")


def check(path, solver, options):
    """0: the same reading.  1: the readings differ.  2: the pass ended early (its work
    limit, memory, a stop) and what it had by then does not differ: no verdict."""
    mine, _ = summary(path)
    cmd = [solver, "--structtensor=1", "--conflicts=0"] + options + [path]
    run = subprocess.run(cmd, capture_output=True, text=True)
    line = next((l for l in run.stdout.splitlines() if l.startswith("c structtensor ")), None)
    if line is None:
        print("the solver printed no line of the pass")
        return 1
    print(line)
    f = dict(kv.split("=", 1) for kv in line.split()[2:] if "=" in kv)
    status = f.get("status", "")
    bad = []
    missing = []

    def same(key, want):
        """Hold a field of the pass's line against the tool's value; a field the line does
        not have is a difference, unless the pass ended early."""
        if key not in f:
            missing.append(key)
        elif f[key] != str(want):
            bad.append(f"{key}: the tool {want}, the pass {f[key]}")
    if mine["status"] == "not-a-tensor":
        if status in ENDED_EARLY:
            missing.append("the decline")
        elif status != "not-a-tensor":
            bad.append(f"the tool declines (at {mine['at']}), the pass says {status}")
    elif status == "not-a-tensor":
        bad.append(f"the pass declines (at {f.get('at')}), the tool reads the file")
    else:
        same("terms", mine["terms"])
        same("dims", "x".join(map(str, mine["dims"])))
        if mine["status"] == "rank-within-bound":
            if "equations" in f:
                bad.append(f"the tool finds no core (rank {mine['rank']}), the pass says {status} with a core")
            else:
                same("rank", mine["rank"])
        elif status == "rank-within-bound":
            bad.append(f"the tool finds a core, the pass says rank-within-bound rank={f.get('rank')}")
        else:
            for key in ("axis", "columns", "rows", "equations", "clauses", "vars"):
                same(key, mine[key])
    if missing and status not in ENDED_EARLY:
        bad.append(f"the pass's line (status {status}) lacks " + ", ".join(missing))
    if status in ("check", "core-has-model"):
        bad.append(f"the pass says {status}: its own reading failed its test")
    for b in bad:
        print("DIFFERS", b)
    if bad:
        return 1
    if missing:
        print(f"NO VERDICT the pass ended early (status {status}, at {f.get('at', '?')}): not compared: " + ", ".join(missing))
        return 2
    print("the same reading")
    return 0


def main():
    args = sys.argv[1:]
    if not args or args[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    cmd, args = args[0], args[1:]
    if cmd == "read":
        summary(args[0])
        return 0
    if cmd == "core":
        path, out = args[0], args[1]
        rule, cols, sub = "light", None, None
        for i, a in enumerate(args):
            if a == "--rule":
                rule = args[i + 1]
            elif a == "--cols":
                cols = int(args[i + 1])
            elif a == "--sub":
                sub = int(args[i + 1])
        try:
            R = read(path)
        except NotRead as e:
            print(f"not read: {e}")
            return 1
        got = core(R, rule, cols, "--zero" in args, sub)
        if got is None:
            print(f"no flattening has rank above {R['t']}: no core")
            return 1
        axis, chosen, sel, eqs = got
        marked = core_vars(R, eqs)
        clauses = core_clauses(R, marked)
        if "--dense" in args:
            new = {v: i + 1 for i, v in enumerate(sorted(marked))}
            clauses = [[new[abs(l)] * (1 if l > 0 else -1) for l in c] for c in clauses]
            write_cnf(out, len(marked), clauses)
        else:
            write_cnf(out, R["nv"], clauses)
        print(f"core ({rule}): columns {chosen} of class {axis}, {len(sel)} rows, {len(eqs)} equations, "
              f"{len(clauses)} clauses, {len(marked)} variables -> {out}")
        return 0
    if cmd == "gen":
        kind = args[0] if args else ""
        if kind not in KINDS or len(args) != KINDS[kind] + 3:
            raise SystemExit(__doc__)
        need = KINDS[kind]
        dims, keep, bit = tensor_of(kind, args[1:1 + need])
        t = int(args[1 + need])
        out = args[2 + need]
        if t < 3:
            raise SystemExit("the form needs three terms or more")
        nv, clauses = formula(dims, keep, bit, t)
        write_cnf(out, nv, clauses)
        print(f"{out}: dims {dims[0]}x{dims[1]}x{dims[2]} terms {t} variables {nv} clauses {len(clauses)}")
        return 0
    if cmd == "shuffle":
        nv, n = shuffle(args[0], args[1], int(args[2]), "--flip" in args)
        print(f"{args[1]}: variables {nv} clauses {n}")
        return 0
    if cmd == "check":
        return check(args[0], args[1], args[2:])
    raise SystemExit("unknown command " + cmd)


if __name__ == "__main__":
    sys.exit(main())
