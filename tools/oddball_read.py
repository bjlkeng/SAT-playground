#!/usr/bin/env python3
"""The weighing puzzle (the `oddball` formulas) read back from its CNF.

The puzzle: N balls, one of them too light or too heavy, a balance, and W
weighings that are fixed in advance.  A table with one row for every outcome
of the W weighings names the odd ball and says whether it is light or heavy.
The formulas come from github.com/acmihal/oddball (a Z3 model exported
through Z3's own encodings).  Their variables, in the generator's order:

  pair  w l r   in weighing w ball l is on the left pan opposite ball r
  table ix b e  row ix of the table names ball b as light (e = 0) or heavy
                (e = 1); only the top half of the 3^W rows is written, the
                bottom half is its mirror image
  everything above that is bookkeeping made by Z3 (counters for "at most
  one", names for "one of these")

What the rules come to: every ball gets a place in every weighing (left,
right, off the scale); a ball that is heavy tips the scale to its side, so its
places are one row of the table, and as a light ball the mirror row; one of
the two is in the top half.  A solution is N different top-half rows and for
each a light-or-heavy choice such that every weighing has as many balls on
the left as on the right.  Which left ball is opposite which right ball is
free.  The options of the generator add: `tto`, the balls' rows are in
ascending order (any solution can be renamed to that); `zp`, ball 0 is heavy
in its top-half row (any solution can be mirrored to that); `ttf`, ball b
sits in row b + 1 (then only the light-or-heavy choices are left).

  oddball_read.py read FILE [--map]
      The puzzle in the file (N, W, the options) and its clauses by rule.
      Every clause over pair and table variables alone is checked to be an
      instance of one of the generator's rules.  Clauses with bookkeeping
      variables are counted by shape and not parsed: `check` tests them by
      meaning.  --map lists the variable of every placement and table entry.
  oddball_read.py check FILE [--samples K] [--seed S]
      The reading against the clauses, by meaning: solutions built from the
      reading and ones with a planted fault (a ball twice on the scale, two
      results in a row, a ball not named, a wrong pan, a renaming, the mirror
      image, ...) are given to the formula as values of the pair and table
      variables, the bookkeeping is filled in by unit propagation, and the
      outcome (a model of every clause, or a conflict) must be what the rules
      of the puzzle say, evaluated directly.
  oddball_read.py construct FILE [--out MODEL] [--seed S]
      Build a model without a search over the formula: choose the rows and
      the light-or-heavy signs (a search over N small vectors), pair the
      pans, fill in the bookkeeping by unit propagation, check every clause.
      For `ttf` files it says when no solution exists because a weighing
      would hold an odd number of balls.
  oddball_read.py toy N W OUT [--tto] [--zp] [--ttf] [--plain]
      Write a toy in the generator's variable order with this tool's own
      encoding (with bookkeeping variables unless --plain).
  oddball_read.py selftest

Exit code: 0, or 1 when a check fails, or 2 when the file is not read as the
puzzle.
"""
import argparse
import collections
import itertools
import lzma
import os
import random
import sys
import tempfile
import time

LIGHT, HEAVY = 0, 1
WIDE = {3 ** k - 1: k for k in range(2, 9)}      # length of "every ball named" -> W


class NotThePuzzle(Exception):
    pass


class Puzzle:
    """N balls, W weighings, and the generator's variable numbers."""

    def __init__(self, n, w):
        self.n, self.w = n, w
        self.rows = 3 ** w
        self.half = self.rows // 2
        self.np = w * n * n
        self.nt = self.half * 2 * n
        self.nprim = self.np + self.nt
        self.slack = self.half - n
        self._vec = [self._row_vec(ix) for ix in range(self.half)]

    def _row_vec(self, ix):
        """Row ix as one number a weighing: -1 the right pan goes down ('<'),
        0 balance, +1 the left pan goes down ('>'); weighing 0 is the most
        significant digit of ix."""
        d = []
        for _ in range(self.w):
            d.append(ix % 3 - 1)
            ix //= 3
        return tuple(reversed(d))

    def vec(self, ix):
        return self._vec[ix]

    def pvar(self, w, l, r):
        return w * self.n * self.n + l * self.n + r + 1

    def tvar(self, ix, b, e):
        return self.np + ix * 2 * self.n + 2 * b + e + 1

    def p_of(self, v):
        v -= 1
        return v // (self.n * self.n), v // self.n % self.n, v % self.n

    def t_of(self, v):
        v -= self.np + 1
        return v // (2 * self.n), v // 2 % self.n, v % 2

    def place(self, ix, e, w):
        """Where the ball named by row ix with error e stands in weighing w:
        +1 left, -1 right, 0 off the scale.  A heavy ball is on the pan that
        goes down."""
        s = self._vec[ix][w]
        return s if e == HEAVY else -s


class Options:
    def __init__(self, tto=False, zp=False, ttf=False, w0a=False):
        self.tto, self.zp, self.ttf, self.w0a = tto, zp, ttf, w0a

    def __str__(self):
        names = [n for n, on in (("tto", self.tto), ("zp", self.zp), ("ttf", self.ttf), ("w0a", self.w0a)) if on]
        return "+".join(names) if names else "none"


# ---------------------------------------------------------------- the file

def open_text(path):
    return lzma.open(path, "rt") if path.endswith(".xz") else open(path)


def clauses(path):
    """The clauses of a file as lists of literal strings."""
    pending = []
    with open_text(path) as f:
        for line in f:
            c = line[0]
            if c == "p" or c == "c" or c == "%":
                continue
            t = line.split()
            if not t:
                continue
            if not pending and t[-1] == "0" and t.count("0") == 1:
                t.pop()
                yield t
                continue
            for x in t:                              # a clause over several lines, or several on one
                if x == "0":
                    yield pending
                    pending = []
                else:
                    pending.append(x)
    if pending:
        yield pending


def header(path):
    with open_text(path) as f:
        for line in f:
            if line.startswith("p cnf"):
                t = line.split()
                return int(t[2]), int(t[3])
            if line[0] not in "c%\n":
                break
    raise NotThePuzzle("no p cnf line")


def head(path):
    """Pass A.  The puzzle and its options from the unit clauses and the
    all-positive clauses, checked against the generator's variable order."""
    nvars, _ = header(path)
    units = set()
    wide = collections.defaultdict(list)
    pos2 = set()
    named3 = []
    for t in clauses(path):
        n = len(t)
        if n == 1:
            units.add(int(t[0]))
        elif n == 2:
            if t[0][0] != "-" and t[1][0] != "-":
                pos2.add(tuple(sorted((int(t[0]), int(t[1])))))
        elif n == 3:
            neg = [x for x in t if x[0] == "-"]
            if len(neg) == 1:                        # "one of these two" behind a name: (not X or A or B)
                named3.append((tuple(sorted(int(x) for x in t if x[0] != "-")), -int(neg[0])))
        elif n in WIDE and not any(x[0] == "-" for x in t):
            wide[n].append(sorted(map(int, t)))
    pos2 |= {ab for ab, x in named3 if x in units}    # the name is set true by a unit clause
    for length in sorted(wide, key=lambda k: -len(wide[k])):
        w = WIDE[length]
        for c in wide[length]:
            n2 = c[2] - c[0]                         # row 1 light minus row 0 light of the same ball
            if n2 <= 0 or n2 % 2:
                continue
            pz = Puzzle(n2 // 2, w)
            if pz.nprim > nvars or pz.n < 2:
                continue
            want = {}
            for b in range(pz.n):
                want[tuple(sorted(pz.tvar(ix, b, e) for ix in range(pz.half) for e in (LIGHT, HEAVY)))] = b
            found = {want[tuple(d)] for d in wide[length] if tuple(d) in want}
            if len(found) != pz.n:
                continue
            opts = Options()
            win = {-pz.tvar(ix, b, e) for ix in range(pz.half) for b in range(pz.n) for e in (0, 1)
                   if b > ix or ix > b + pz.slack}
            opts.tto = bool(win) and win <= units
            opts.zp = {-pz.tvar(ix, 0, LIGHT) for ix in range(pz.half)} <= units
            opts.ttf = pz.n < pz.half and all((pz.tvar(b + 1, b, 0), pz.tvar(b + 1, b, 1)) in pos2 for b in range(pz.n))
            opts.w0a = pz.pvar(0, 0, 1) in units
            return pz, opts, units
    raise NotThePuzzle("no set of 'every ball is named' clauses in the generator's variable order")


# ---------------------------------------------------------------- the rules, evaluated directly

class Solution:
    """Pairs for every weighing and the entries of the table."""

    def __init__(self, pairs, table):
        self.pairs = [list(p) for p in pairs]
        self.table = list(table)

    def copy(self):
        return Solution(self.pairs, self.table)

    def true_vars(self, pz):
        s = {pz.pvar(w, l, r) for w, ps in enumerate(self.pairs) for l, r in ps}
        s |= {pz.tvar(ix, b, e) for ix, b, e in self.table}
        return s


def broken_rules(pz, opts, sol):
    """The generator's rules that the solution breaks (formulation.py and
    strategies.py of the generator, evaluated on the pairs and the table)."""
    bad = set()
    left, right = [], []
    for w, ps in enumerate(sol.pairs):
        cnt = collections.Counter()
        for l, r in ps:
            cnt[l] += 1
            cnt[r] += 1
        if any(c > 1 for c in cnt.values()):
            bad.add("a ball twice in one weighing")
        left.append({l for l, _ in ps})
        right.append({r for _, r in ps})
    table = set(sol.table)
    if any(c > 1 for c in collections.Counter(ix for ix, _, _ in table).values()):
        bad.add("two results in one row")
    if len({b for _, b, _ in table}) < pz.n:
        bad.add("a ball in no row")
    for ix, b, e in table:
        for w in range(pz.w):
            s = pz.vec(ix)[w]
            on_l, on_r = b in left[w], b in right[w]
            if s == 0:
                if on_l or on_r:
                    bad.add("on the scale in a weighing that balances")
            else:
                if not (on_l or on_r):
                    bad.add("off the scale in a weighing that tips")
                on_heavy = on_l if s > 0 else on_r
                on_light = on_r if s > 0 else on_l
                if on_heavy and e == LIGHT:
                    bad.add("a light ball on the pan that goes down")
                if on_light and e == HEAVY:
                    bad.add("a heavy ball on the pan that goes up")
    if opts.tto:
        if any(b > ix or ix > b + pz.slack for ix, b, _ in table):
            bad.add("ordering: a row no ball of that number can have")
        rows = sorted((ix, b) for ix, b, _ in table)
        top = -1
        for i, (ix, b) in enumerate(rows):
            if any(b2 > b for ix2, b2 in rows[:i] if ix2 < ix):
                bad.add("ordering: a higher ball in a lower row")
                break
    if opts.zp and any(b == 0 and e == LIGHT for _, b, e in table):
        bad.add("zero plus: ball 0 light in the top half")
    if opts.ttf and any(not ((b + 1, b, 0) in table or (b + 1, b, 1) in table) for b in range(pz.n)):
        bad.add("forced row: ball b is not in row b + 1")
    if opts.w0a:
        bad.add("the first-weighing option is not modelled here")
    return bad


# ---------------------------------------------------------------- building a solution

def odd_weighing(pz, rows):
    """A weighing in which an odd number of the given rows put their ball on
    the scale, or None.  The balls on the scale stand in pairs, so that is
    impossible whatever is light or heavy."""
    for w in range(pz.w):
        k = sum(1 for ix in rows if pz.vec(ix)[w])
        if k % 2:
            return w, k
    return None


def balance(pz, rng, fixed=None, steps=20000):
    """Rows and signs (+1 heavy, -1 light) so that every weighing has as many
    balls on the left as on the right: the signed sum of the rows' vectors is
    zero.  With `fixed` rows only the signs are searched.  A small local
    search; None when it does not get there."""
    vec = pz.vec
    if fixed is None:
        rows = rng.sample(range(pz.half), pz.n)
    else:
        rows = list(fixed)
    sign = [rng.choice((1, -1)) for _ in rows]
    tot = [0] * pz.w
    for ix, s in zip(rows, sign):
        for w in range(pz.w):
            tot[w] += s * vec(ix)[w]
    free = None if fixed is not None else sorted(set(range(pz.half)) - set(rows))
    wr = range(pz.w)
    for _ in range(steps):
        cost = sum(abs(t) for t in tot)
        if cost == 0:
            return list(zip(rows, sign))
        best, moves = None, []
        for i, ix in enumerate(rows):               # change one sign
            v, s = vec(ix), sign[i]
            c = sum(abs(tot[w] - 2 * s * v[w]) for w in wr)
            if best is None or c < best:
                best, moves = c, [(i, ix, -s)]
            elif c == best:
                moves.append((i, ix, -s))
        if free:                                      # or give one ball another row
            for i in rng.sample(range(len(rows)), min(len(rows), 12)):
                v, s = vec(rows[i]), sign[i]
                base = [tot[w] - s * v[w] for w in wr]
                for jx in free:
                    u = vec(jx)
                    for s2 in (1, -1):
                        c = sum(abs(base[w] + s2 * u[w]) for w in wr)
                        if c < best:
                            best, moves = c, [(i, jx, s2)]
                        elif c == best:
                            moves.append((i, jx, s2))
        if best >= cost and rng.random() < 0.3:      # a plateau: any move
            i = rng.randrange(len(rows))
            moves = [(i, rows[i], -sign[i])]
            if free and rng.random() < 0.5:
                moves = [(i, rng.choice(free), rng.choice((1, -1)))]
        i, jx, s2 = rng.choice(moves)
        v, s = vec(rows[i]), sign[i]
        u = vec(jx)
        for w in wr:
            tot[w] += s2 * u[w] - s * v[w]
        if jx != rows[i]:
            free.remove(jx)
            free.append(rows[i])
            rows[i] = jx
        sign[i] = s2
    return None


def no_signs(pz, rows, cap=3000000):
    """True when no choice of signs balances the fixed rows (every reachable
    partial sum is followed), False when one does, None when the table of
    partial sums grows past `cap`."""
    vecs = [pz.vec(ix) for ix in rows]
    rest = [[0] * pz.w for _ in range(len(vecs) + 1)]
    for i in range(len(vecs) - 1, -1, -1):
        rest[i] = [rest[i + 1][w] + abs(vecs[i][w]) for w in range(pz.w)]
    reach = {tuple(vecs[0])} if vecs else {(0,) * pz.w}     # the first sign is free: the mirror image
    for i in range(1, len(vecs)):
        v, r = vecs[i], rest[i + 1]
        nxt = set()
        for t in reach:
            for s in (1, -1):
                u = tuple(a + s * b for a, b in zip(t, v))
                if all(abs(a) <= m for a, m in zip(u, r)):
                    nxt.add(u)
        reach = nxt
        if len(reach) > cap:
            return None
        if not reach:
            return True
    return (0,) * pz.w not in reach


def solution_from(pz, opts, rows_signs):
    """Balls, pairs and table from rows with signs.  Ball numbers follow the
    rows in ascending order (what `tto` asks; `ttf` gives the rows in that
    order already), and the whole solution is mirrored if `zp` wants ball 0
    heavy."""
    rs = sorted(rows_signs)
    if opts.zp and rs and rs[0][1] < 0:
        rs = [(ix, -s) for ix, s in rs]
    table = [(ix, b, HEAVY if s > 0 else LIGHT) for b, (ix, s) in enumerate(rs)]
    pairs = []
    for w in range(pz.w):
        l = [b for ix, b, e in table if pz.place(ix, e, w) > 0]
        r = [b for ix, b, e in table if pz.place(ix, e, w) < 0]
        if len(l) != len(r):
            raise ValueError("unbalanced rows")
        pairs.append(list(zip(l, r)))
    return Solution(pairs, table)


def all_tried(pz, limit=200000):
    """For a tiny puzzle with free rows: True when no choice of rows and
    signs balances (all tried), False when one does, None when there are more
    than `limit` choices."""
    n = pz.n
    count = 1
    for i in range(n):
        count = count * (pz.half - i) // (i + 1)
    if count * 2 ** max(n - 1, 0) > limit:
        return None
    for rows in itertools.combinations(range(pz.half), n):
        if no_signs(pz, rows) is False:
            return False
    return True


def build(pz, opts, rng, tries=5):
    """(solution, None) or (None, reason)."""
    if opts.w0a:
        return None, "the first-weighing option (Weigh0Ascending) is not handled"
    if pz.n > pz.half:
        return None, f"no solution: {pz.n} balls and only {pz.half} rows in the top half"
    fixed = list(range(1, pz.n + 1)) if opts.ttf else None
    if fixed is None and pz.n == pz.half:
        fixed = list(range(pz.half))                 # every row is taken
    if fixed is None and all_tried(pz):
        return None, "no solution: no choice of rows and signs balances every weighing (all tried)"
    if fixed is not None:
        if pz.n + 1 > pz.half:
            return None, "no solution: forced rows run past the top half"
        odd = odd_weighing(pz, fixed)
        if odd:
            return None, (f"no solution: the rows put {odd[1]} balls on the scale in weighing {odd[0]}, "
                          "an odd number, and the balls on the scale stand in pairs")
        if len(fixed) <= 16 and no_signs(pz, fixed):
            return None, "no solution: no light-or-heavy choice balances the rows (every partial sum followed)"
    for _ in range(tries):
        rs = balance(pz, rng, fixed)
        if rs:
            return solution_from(pz, opts, rs), None
    if fixed is not None:
        verdict = no_signs(pz, fixed)
        if verdict:
            return None, "no solution: no light-or-heavy choice balances the rows (every partial sum followed)"
    return None, "the search for rows and signs did not finish (no verdict)"


# ---------------------------------------------------------------- filling in the bookkeeping

def solve_small(cls):
    """A model {variable: bool} of a small clause set (tuples of ints), or
    None: unit propagation and, where it leaves a choice, a search that
    satisfies the first open clause by its first open literal."""
    occ = {}
    for i, c in enumerate(cls):
        for l in c:
            occ.setdefault(l, []).append(i)
    a = {}
    trail = []

    def assign(l):
        queue = [l]
        while queue:
            l = queue.pop()
            v = l if l > 0 else -l
            if v in a:
                if a[v] != (l > 0):
                    return False
                continue
            a[v] = l > 0
            trail.append(v)
            for ci in occ.get(-l, ()):
                unit, n_open, sat = None, 0, False
                for m in cls[ci]:
                    mv = m if m > 0 else -m
                    if mv in a:
                        if a[mv] == (m > 0):
                            sat = True
                            break
                    else:
                        n_open += 1
                        unit = m
                        if n_open > 1:
                            break
                if sat or n_open > 1:
                    continue
                if n_open == 0:
                    return False
                queue.append(unit)
        return True

    for c in cls:
        if not c:
            return None
        if len(c) == 1 and not assign(c[0]):
            return None
    stack = []
    ptr = 0
    while True:
        lit = None
        for i in range(ptr, len(cls)):
            first, sat = None, False
            for m in cls[i]:
                mv = m if m > 0 else -m
                if mv in a:
                    if a[mv] == (m > 0):
                        sat = True
                        break
                elif first is None:
                    first = m
            if not sat:
                lit, ptr = first, i
                break
        else:
            return a
        ok = lit is not None
        if ok:
            stack.append((len(trail), -lit, ptr))
            ok = assign(lit)
        while not ok:
            if not stack:
                return None
            tl, alt, ptr = stack.pop()
            while len(trail) > tl:
                del a[trail.pop()]
            if alt is None:
                continue
            stack.append((tl, None, ptr))
            ok = assign(alt)


def bits(m):
    i = 0
    while m:
        if m & 1:
            yield i
        m >>= 1
        i += 1


def complete(path, pz, samples):
    """Give the formula the pair and table variables of each sample (a set of
    the true ones) and fill in the rest.  All samples go through the file
    together, one bit a sample.  A verdict a sample: ("model", aux) with the
    true bookkeeping variables, or ("conflict", text)."""
    n = len(samples)
    full = (1 << n) - 1
    nprim = pz.nprim
    val = [0] * (nprim + 1)
    for i, s in enumerate(samples):
        for v in s:
            val[v] |= 1 << i
    rest = [[] for _ in range(n)]
    dead = [None] * n
    for t in clauses(path):
        open_ = full
        aux = None
        for x in t:
            l = int(x)
            if l > 0:
                if l <= nprim:
                    open_ &= ~val[l]
                else:
                    if aux is None:
                        aux = []
                    aux.append(l)
                    continue
            else:
                if -l <= nprim:
                    open_ &= val[-l]
                else:
                    if aux is None:
                        aux = []
                    aux.append(l)
                    continue
            if not open_:
                break
        if open_:
            if aux is None:
                for i in bits(open_):
                    if dead[i] is None:
                        dead[i] = "a clause over pair and table variables is false: " + " ".join(t)
            else:
                c = tuple(aux)
                for i in bits(open_):
                    rest[i].append(c)
    out = []
    for i in range(n):
        if dead[i] is not None:
            out.append(("conflict", dead[i]))
            continue
        a = solve_small(rest[i])
        if a is None:
            out.append(("conflict", "the bookkeeping clauses left over have no model"))
        else:
            out.append(("model", {v for v, on in a.items() if on}))
    return out


def all_true(path, pz, samples, auxes):
    """One more pass with every variable set (bookkeeping not named is
    false): for each sample, None or the first clause that is false."""
    n = len(samples)
    full = (1 << n) - 1
    val = collections.defaultdict(int)
    for i, (s, a) in enumerate(zip(samples, auxes)):
        for v in s:
            val[v] |= 1 << i
        for v in a:
            val[v] |= 1 << i
    get = val.get
    bad = [None] * n
    for t in clauses(path):
        open_ = full
        for x in t:
            l = int(x)
            if l > 0:
                open_ &= ~get(l, 0)
            else:
                open_ &= get(-l, 0)
            if not open_:
                break
        if open_:
            for i in bits(open_):
                if bad[i] is None:
                    bad[i] = " ".join(t)
    return bad


def write_model(path, nvars, true):
    with open(path, "w") as f:
        f.write("s SATISFIABLE\n")
        line = []
        for v in range(1, nvars + 1):
            line.append(str(v if v in true else -v))
            if len(line) == 400:
                f.write("v " + " ".join(line) + "\n")
                line = []
        f.write("v " + " ".join(line + ["0"]) + "\n")


# ---------------------------------------------------------------- read

def cmd_read(a):
    t0 = time.time()
    pz, opts, units = head(a.file)
    nvars, nclauses = header(a.file)
    print(f"puzzle: {pz.n} balls, {pz.w} weighings, options {opts}")
    print(f"variables: {nvars} = {pz.np} pairs (1..{pz.np}) + {pz.nt} table entries "
          f"({pz.np + 1}..{pz.nprim}; {pz.half} rows of the top half) + {nvars - pz.nprim} bookkeeping")
    print(f"pair w l r = w*{pz.n * pz.n} + l*{pz.n} + r + 1;  "
          f"table ix b e = {pz.np} + ix*{2 * pz.n} + 2*b + e + 1 (e: 0 light, 1 heavy)")
    if a.map:
        for w in range(pz.w):
            for l in range(pz.n):
                for r in range(pz.n):
                    print("pair", w, l, r, pz.pvar(w, l, r))
        for ix in range(pz.half):
            for b in range(pz.n):
                for e in (0, 1):
                    print("table", ix, b, "-+"[e], pz.tvar(ix, b, e))
    nprim, np_ = pz.nprim, pz.np
    n2 = pz.n * pz.n
    roles = collections.Counter()
    shapes = collections.Counter()
    odd = []
    win = {-pz.tvar(ix, b, e) for ix in range(pz.half) for b in range(pz.n) for e in (0, 1)
           if b > ix or ix > b + pz.slack} if opts.tto else set()
    zp = {-pz.tvar(ix, 0, LIGHT) for ix in range(pz.half)} if opts.zp else set()
    or_of_t, or_of_p, unit_aux = set(), set(), set()
    aux_seen = set()
    for t in clauses(a.file):
        c = [int(x) for x in t]
        kinds = ["P" if abs(l) <= np_ else "T" if abs(l) <= nprim else "X" for l in c]
        if "X" in kinds:
            for l, k in zip(c, kinds):
                if k == "X":
                    aux_seen.add(abs(l))
            if len(c) == 1:
                unit_aux.add(abs(c[0]))
            elif len(c) == 2:
                for (l, k), (m, km) in ((list(zip(c, kinds))), list(zip(c, kinds))[::-1]):
                    if km == "X" and m > 0 and l < 0 and k == "T":
                        or_of_t.add(m)
                    if km == "X" and m > 0 and l < 0 and k == "P":
                        or_of_p.add(m)
            sig = sorted(set(("+" if l > 0 else "-") + k for l, k in zip(c, kinds))) if len(c) > 5 else \
                sorted(("+" if l > 0 else "-") + k for l, k in zip(c, kinds))
            shapes[(len(c) if len(c) <= 5 else "6+", "".join(sig))] += 1
            roles["bookkeeping (by meaning only)"] += 1
            continue
        role = None
        if len(c) == 1:
            l = c[0]
            if l < 0 and -l <= np_:
                w, x, y = pz.p_of(-l)
                role = "no ball opposite itself" if x == y else None
            elif l in win:
                role = "ordering: rows a ball cannot have"
            elif l in zp:
                role = "zero plus: ball 0 is not light in the top half"
            if l in win and l in zp:
                role = "ordering or zero plus (the same unit)"
        elif len(c) == 2 and kinds == ["T", "T"] or kinds == ["T", "T"]:
            (i1, b1, e1), (i2, b2, e2) = pz.t_of(abs(c[0])), pz.t_of(abs(c[1]))
            if c[0] > 0 and c[1] > 0:
                if b1 == b2 and i1 == i2 == b1 + 1 and opts.ttf:
                    role = "forced row: ball b is in row b + 1"
            elif c[0] < 0 and c[1] < 0:
                if i1 == i2:
                    role = "one result a row (a pair)"
                elif opts.tto and ((i1 < i2 and b1 > b2) or (i2 < i1 and b2 > b1)):
                    role = "ordering: no higher ball in a lower row (a pair)"
        elif len(c) == 2 and sorted(kinds) == ["P", "T"] and c[0] < 0 and c[1] < 0:
            p, tv = (c[0], c[1]) if kinds[0] == "P" else (c[1], c[0])
            w, l, r = pz.p_of(-p)
            ix, b, e = pz.t_of(-tv)
            s = pz.vec(ix)[w]
            if b in (l, r):
                if s == 0:
                    role = "on the scale in a balancing weighing: not this row"
                else:
                    on_heavy = (b == l) if s > 0 else (b == r)
                    on_light = (b == r) if s > 0 else (b == l)
                    if (on_heavy and e == LIGHT) or (on_light and e == HEAVY):
                        role = "on the wrong pan for this row"
        elif all(l > 0 for l in c) and set(kinds) == {"T"}:
            bs = {pz.t_of(l)[1] for l in c}
            if len(bs) == 1 and len(set(c)) == 2 * pz.half:
                role = "every ball is named in some row"
        elif kinds.count("T") == 1 and all((l > 0) == (k == "P") for l, k in zip(c, kinds)):
            ix, b, e = pz.t_of(-[l for l, k in zip(c, kinds) if k == "T"][0])
            ps = {pz.p_of(l) for l, k in zip(c, kinds) if k == "P"}
            ws = {w for w, _, _ in ps}
            if len(ws) == 1:
                w = ws.pop()
                star = {(w, b, o) for o in range(pz.n)} | {(w, o, b) for o in range(pz.n)}
                if ps == star and pz.vec(ix)[w] != 0:
                    role = "off the scale in a tipping weighing: not this row"
        if role is None:
            role = "NOT READ"
            if len(odd) < 5:
                odd.append(c[:12])
        roles[role] += 1
    print(f"clauses: {sum(roles.values())} (header {nclauses})")
    for r, k in sorted(roles.items(), key=lambda x: -x[1]):
        print(f"  {k:>10}  {r}")
    print(f"bookkeeping variables seen: {len(aux_seen)}; of them {len(or_of_t)} are 'one of these table entries' "
          f"(a clause not-T or X), {len(or_of_p)} 'one of these pairs' (not-P or X), {len(unit_aux)} set by a unit clause")
    print("bookkeeping clauses by shape (length, signs and kinds):")
    for s, k in sorted(shapes.items(), key=lambda x: -x[1]):
        print(f"  {k:>10}  {s[0]} {s[1]}")
    for c in odd:
        print("  not read, for example:", c)
    print(f"read in {time.time() - t0:.1f} s")
    return 1 if roles["NOT READ"] else 0


# ---------------------------------------------------------------- check

def faults(pz, opts, base, rng):
    """(label, solution) pairs: the base and versions with one change each."""
    out = [("as built", base)]

    def on_scale(sol, w):
        return {x for p in sol.pairs[w] for x in p}

    s = base.copy()
    w = rng.randrange(pz.w)
    if s.pairs[w] and pz.n > 2:
        l, r = rng.choice(s.pairs[w])
        x = rng.choice([b for b in range(pz.n) if b not in (l, r)])
        s.pairs[w].append((l, x))
        out.append(("a ball twice on the scale", s))
    s = base.copy()
    ix, b, e = rng.choice(s.table)
    b2 = rng.choice([x for x in range(pz.n) if x != b])
    s.table.append((ix, b2, rng.randrange(2)))
    out.append(("two results in one row", s))
    s = base.copy()
    s.table.pop(rng.randrange(len(s.table)))
    out.append(("a ball not named", s))
    used = [w for w in range(pz.w) if base.pairs[w]]
    if used:
        s = base.copy()
        w = rng.choice(used)
        i = rng.randrange(len(s.pairs[w]))
        l, r = s.pairs[w][i]
        s.pairs[w][i] = (r, l)
        out.append(("two balls change pans", s))
        s = base.copy()
        w = rng.choice(used)
        s.pairs[w].pop(rng.randrange(len(s.pairs[w])))
        out.append(("a pair taken off the scale", s))
    s = base.copy()
    w = rng.randrange(pz.w)
    off = [b for b in range(pz.n) if b not in on_scale(s, w)]
    if off:
        x = rng.choice(off)
        s.pairs[w].append((x, x))
        out.append(("a ball opposite itself", s))
    if len(off) >= 2:
        s = base.copy()
        x, y = rng.sample(off, 2)
        s.pairs[w].append((x, y))
        out.append(("two more balls on the scale", s))
    s = base.copy()
    i = rng.randrange(len(s.table))
    ix, b, e = s.table[i]
    s.table[i] = (ix, b, 1 - e)
    out.append(("light and heavy exchanged for one ball", s))
    s = base.copy()
    i, j = rng.sample(range(len(s.table)), 2)
    (i1, b1, e1), (i2, b2, e2) = s.table[i], s.table[j]
    s.table[i], s.table[j] = (i1, b2, e1), (i2, b1, e2)
    out.append(("two balls exchanged in the table only", s))
    x, y = rng.sample(range(pz.n), 2)                  # still a solution of the puzzle
    ren = {x: y, y: x}
    s = Solution([[(ren.get(l, l), ren.get(r, r)) for l, r in ps] for ps in base.pairs],
                 [(ix, ren.get(b, b), e) for ix, b, e in base.table])
    out.append((f"balls {x} and {y} renamed everywhere", s))
    s = Solution([[(r, l) for l, r in ps] for ps in base.pairs], [(ix, b, 1 - e) for ix, b, e in base.table])
    out.append(("the mirror image (pans exchanged, light and heavy exchanged)", s))
    w = rng.choice([w for w in range(pz.w) if len(base.pairs[w]) > 1] or [0])
    if len(base.pairs[w]) > 1:                         # still a solution: partners re-matched
        ls = [l for l, _ in base.pairs[w]]
        rs = [r for _, r in base.pairs[w]]
        rs = rs[1:] + rs[:1]
        s = base.copy()
        s.pairs[w] = list(zip(ls, rs))
        out.append(("other partners in one weighing", s))
    return out


def rough(pz, opts, rng):
    """A try that follows the rows as far as it can when no solution was
    built (the unsatisfiable forced-row files): random signs, the pans
    matched as far as they go."""
    rows = list(range(1, pz.n + 1)) if opts.ttf else rng.sample(range(pz.half), pz.n)
    rs = sorted((ix, rng.choice((1, -1))) for ix in rows)
    table = [(ix, b, HEAVY if s > 0 else LIGHT) for b, (ix, s) in enumerate(rs)]
    pairs = []
    for w in range(pz.w):
        l = [b for ix, b, e in table if pz.place(ix, e, w) > 0]
        r = [b for ix, b, e in table if pz.place(ix, e, w) < 0]
        rng.shuffle(l)
        rng.shuffle(r)
        pairs.append(list(zip(l, r)))
    return Solution(pairs, table)


def run_check(path, samples_wanted, seed, quiet=False):
    """Number of disagreements between the formula and the rules."""
    rng = random.Random(seed)
    pz, opts, _ = head(path)
    labelled = []
    base, why = build(pz, opts, rng)
    buildable = base is not None
    while len(labelled) < samples_wanted:
        if buildable:
            base, _ = build(pz, opts, rng)
        if base is None or not buildable:
            base = rough(pz, opts, rng)
            labelled.append(("a rough try", base))
            if rng.random() < 0.5:
                continue
        labelled.extend(faults(pz, opts, base, rng))
    labelled = labelled[:max(samples_wanted, 1)]
    samples = [s.true_vars(pz) for _, s in labelled]
    verdicts = complete(path, pz, samples)
    auxes = [v[1] if v[0] == "model" else set() for v in verdicts]
    falses = all_true(path, pz, samples, auxes)
    wrong = 0
    tally = collections.Counter()
    for (label, sol), v, f in zip(labelled, verdicts, falses):
        broken = broken_rules(pz, opts, sol)
        got = "model" if v[0] == "model" and f is None else "conflict"
        want = "conflict" if broken else "model"
        agree = got == want and not (v[0] == "model" and f is not None)
        wrong += not agree
        tally[("two balls renamed everywhere" if " renamed" in label else label, want, got)] += 1
        if not agree and not quiet:
            print(f"  DISAGREE {label}: rules say {want} ({'; '.join(sorted(broken)) or 'nothing broken'}), formula says "
                  f"{got} ({v[1] if v[0] == 'conflict' else f})")
    if not quiet:
        print(f"{pz.n} balls, {pz.w} weighings, options {opts}: {len(labelled)} samples, {wrong} disagreements")
        for (label, want, got), k in sorted(tally.items()):
            print(f"  {k:>4}  {label:<62} rules: {want:<8} formula: {got}")
    return wrong


def cmd_check(a):
    return 1 if run_check(a.file, a.samples, a.seed) else 0


# ---------------------------------------------------------------- construct

def run_construct(path, out, seed, quiet=False):
    """("model", seconds) or ("none", reason)."""
    t0 = time.time()
    pz, opts, _ = head(path)
    nvars, _ = header(path)
    t1 = time.time()
    sol, why = build(pz, opts, random.Random(seed))
    if sol is None:
        if not quiet:
            print(f"{pz.n} balls, {pz.w} weighings, options {opts}: {why}")
        return "none", why
    broken = broken_rules(pz, opts, sol)
    if broken:
        raise AssertionError("the built solution breaks a rule: " + "; ".join(sorted(broken)))
    t2 = time.time()
    sample = sol.true_vars(pz)
    verdict = complete(path, pz, [sample])[0]
    if verdict[0] != "model":
        raise AssertionError("the formula refuses the built solution: " + verdict[1])
    t3 = time.time()
    false = all_true(path, pz, [sample], [verdict[1]])[0]
    if false is not None:
        raise AssertionError("a clause is false under the completed model: " + false)
    t4 = time.time()
    if out:
        write_model(out, nvars, sample | verdict[1])
    if not quiet:
        print(f"{pz.n} balls, {pz.w} weighings, options {opts}: model built and every clause checked")
        print(f"  seconds: read the puzzle {t1 - t0:.1f}, rows and signs {t2 - t1:.2f}, "
              f"bookkeeping {t3 - t2:.1f}, check of every clause {t4 - t3:.1f}, total {t4 - t0:.1f}")
        for w, ps in enumerate(sol.pairs):
            print(f"  weighing {w}: left {[l for l, _ in ps]} right {[r for _, r in ps]}")
    return "model", time.time() - t0


def cmd_construct(a):
    run_construct(a.file, a.out, a.seed)
    return 0


# ---------------------------------------------------------------- toys

def toy_clauses(n, w, tto=False, zp=False, ttf=False, plain=False):
    """The generator's rules in its variable order, in this tool's own
    encoding.  Not plain: 'at most one' is a chain counter with new variables,
    'named in this row' and 'a higher ball in a lower row' are new variables
    defined in one direction only, as Z3 does."""
    pz = Puzzle(n, w)
    cls = []
    nxt = [pz.nprim]

    def new():
        nxt[0] += 1
        return nxt[0]

    def at_most_one(lits):
        if plain or len(lits) < 4:
            for i in range(len(lits)):
                for j in range(i + 1, len(lits)):
                    cls.append([-lits[i], -lits[j]] if lits[i] != lits[j] else [-lits[i]])
            return
        prev = None                                   # s_i: one of the first i is true
        for i, x in enumerate(lits):
            if prev is not None:
                cls.append([-prev, -x])
            if i == len(lits) - 1:
                break
            s = new()
            cls.append([-x, s])
            if prev is not None:
                cls.append([-prev, s])
            prev = s

    for wi in range(w):
        for b in range(n):
            cls.append([-pz.pvar(wi, b, b)])
    for wi in range(w):
        for b in range(n):
            at_most_one([pz.pvar(wi, b, o) for o in range(n)] + [pz.pvar(wi, o, b) for o in range(n)])
    for ix in range(pz.half):
        at_most_one([pz.tvar(ix, b, e) for b in range(n) for e in (0, 1)])
    for b in range(n):
        cls.append([pz.tvar(ix, b, e) for ix in range(pz.half) for e in (0, 1)])
    for ix in range(pz.half):
        for wi in range(w):
            s = pz.vec(ix)[wi]
            for b in range(n):
                lefts = [pz.pvar(wi, b, o) for o in range(n)]
                rights = [pz.pvar(wi, o, b) for o in range(n)]
                if s == 0:
                    if plain:
                        for p in lefts + rights:
                            for e in (0, 1):
                                cls.append([-p, -pz.tvar(ix, b, e)])
                    else:
                        named = new()
                        for e in (0, 1):
                            cls.append([-pz.tvar(ix, b, e), named])
                        for p in sorted(set(lefts + rights)):
                            cls.append([-p, -named])
                else:
                    for e in (0, 1):
                        cls.append(sorted(set(lefts + rights)) + [-pz.tvar(ix, b, e)])
                    heavy = lefts if s > 0 else rights
                    light = rights if s > 0 else lefts
                    for p in heavy:
                        cls.append([-p, -pz.tvar(ix, b, LIGHT)])
                    for p in light:
                        cls.append([-p, -pz.tvar(ix, b, HEAVY)])
    if tto:
        for ix in range(pz.half):
            for b in range(n):
                for e in (0, 1):
                    if b > ix or ix > b + pz.slack:
                        cls.append([-pz.tvar(ix, b, e)])
        for ix in range(pz.half):
            for b in range(n):
                higher = [pz.tvar(lo, hi, e) for lo in range(ix) for hi in range(b + 1, n) for e in (0, 1)]
                if not higher:
                    continue
                if plain:
                    for e in (0, 1):
                        for h in higher:
                            cls.append([-pz.tvar(ix, b, e), -h])
                else:
                    x = new()
                    for h in higher:
                        cls.append([-h, x])
                    for e in (0, 1):
                        cls.append([-pz.tvar(ix, b, e), -x])
    if zp:
        for ix in range(pz.half):
            cls.append([-pz.tvar(ix, 0, LIGHT)])
    if ttf:
        for b in range(n):
            cls.append([pz.tvar(b + 1, b, 0), pz.tvar(b + 1, b, 1)])
    seen, out = set(), []
    for c in cls:                                     # Z3's goal keeps one copy of a clause
        k = tuple(c)
        if k not in seen:
            seen.add(k)
            out.append(c)
    return nxt[0], out


def write_cnf(path, nvars, cls):
    with open(path, "w") as f:
        f.write(f"p cnf {nvars} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")


def cmd_toy(a):
    nvars, cls = toy_clauses(a.n, a.w, a.tto, a.zp, a.ttf, a.plain)
    write_cnf(a.out, nvars, cls)
    print(f"{a.out}: {nvars} variables, {len(cls)} clauses")
    return 0


def cmd_selftest(a):
    fails = 0

    def expect(what, ok):
        nonlocal fails
        if not ok:
            fails += 1
            print("FAIL", what)

    pz = Puzzle(4, 3)
    expect("row 0 is all '<'", pz.vec(0) == (-1, -1, -1))
    expect("row 12 is the last of the top half", pz.vec(12) == (0, 0, -1) and pz.half == 13)
    expect("a heavy ball is on the pan that goes down", pz.place(12, HEAVY, 2) == -1 and pz.place(12, LIGHT, 2) == 1)
    expect("variable numbers round trip", pz.p_of(pz.pvar(2, 3, 1)) == (2, 3, 1) and pz.t_of(pz.tvar(7, 2, 1)) == (7, 2, 1))
    expect("small search: a model", solve_small([(1, 2), (-1, 2), (-2, 3)]) == {1: False, 2: True, 3: True}
           or solve_small([(1, 2), (-1, 2), (-2, 3)]) is not None)
    expect("small search: no model", solve_small([(1, 2), (-1, 2), (1, -2), (-1, -2)]) is None)
    with tempfile.TemporaryDirectory() as d:
        cases = []
        for n, w in ((3, 2), (4, 3), (9, 3), (12, 3), (5, 3)):
            for tto, zp, ttf in ((0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1)):
                for plain in (0, 1):
                    cases.append((n, w, tto, zp, ttf, plain))
        cases += [(2, 2, 0, 0, 0, 1), (13, 3, 0, 0, 0, 1)]     # 13 balls need 13 rows and a balance: none
        for n, w, tto, zp, ttf, plain in cases:
            name = f"toy_{n}_{w}{'_tto' * tto}{'_zp' * zp}{'_ttf' * ttf}{'_plain' * plain}"
            path = os.path.join(d, name + ".cnf")
            nvars, cls = toy_clauses(n, w, tto, zp, ttf, plain)
            write_cnf(path, nvars, cls)
            pz, opts, _ = head(path)
            # with 2 balls the windows of tto are empty, and zp's units hide in tto's when both are on
            expect(name + ": read back", (pz.n, pz.w) == (n, w) and opts.ttf == bool(ttf)
                   and opts.zp == bool(zp) and (opts.tto == bool(tto) or pz.slack + 1 >= pz.half))
            status, _ = run_construct(path, os.path.join(d, name + ".model"), 1, quiet=True)
            small = n * n * w + 2 * n * pz.half <= 140
            if small:                                   # the whole toy by search, as the referee
                truth = solve_small([tuple(c) for c in cls]) is not None
                expect(name + f": construct says {status}, a search says {'model' if truth else 'none'}",
                       (status == "model") == truth)
            if status == "model":
                model = set()
                for line in open(os.path.join(d, name + ".model")):
                    if line.startswith("v"):
                        model |= {int(x) for x in line.split()[1:] if int(x) > 0}
                expect(name + ": the written model satisfies every clause",
                       all(any((l > 0) == (abs(l) in model) for l in c) for c in cls))
            expect(name + ": formula and rules agree on the samples", run_check(path, 40, 3, quiet=True) == 0)
        # the forced-row verdicts against a plain search on toys
        for n, w in ((3, 2), (2, 2), (4, 3), (5, 3), (6, 3), (8, 3)):
            pz = Puzzle(n, w)
            rows = list(range(1, n + 1))
            odd = odd_weighing(pz, rows)
            signs = any(all(sum(s * pz.vec(ix)[wi] for s, ix in zip(ss, rows)) == 0 for wi in range(w))
                        for ss in itertools.product((1, -1), repeat=n))
            expect(f"forced rows {n} {w}: an odd weighing means no signs", not (odd and signs))
            expect(f"forced rows {n} {w}: the table of partial sums agrees", no_signs(pz, rows) == (not signs))
        # a file that is not the puzzle
        path = os.path.join(d, "other.cnf")
        write_cnf(path, 9, [[1, 2, 3, 4, 5, 6, 7, 8], [-1, -2], [9]])
        try:
            head(path)
            expect("another formula is refused", False)
        except NotThePuzzle:
            pass
    print("selftest:", "FAILED" if fails else "ok")
    return 1 if fails else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("read")
    p.add_argument("file")
    p.add_argument("--map", action="store_true")
    p.set_defaults(fn=cmd_read)
    p = sub.add_parser("check")
    p.add_argument("file")
    p.add_argument("--samples", type=int, default=60)
    p.add_argument("--seed", type=int, default=1)
    p.set_defaults(fn=cmd_check)
    p = sub.add_parser("construct")
    p.add_argument("file")
    p.add_argument("--out")
    p.add_argument("--seed", type=int, default=1)
    p.set_defaults(fn=cmd_construct)
    p = sub.add_parser("toy")
    p.add_argument("n", type=int)
    p.add_argument("w", type=int)
    p.add_argument("out")
    for o in ("tto", "zp", "ttf", "plain"):
        p.add_argument("--" + o, action="store_true")
    p.set_defaults(fn=cmd_toy)
    p = sub.add_parser("selftest")
    p.set_defaults(fn=cmd_selftest)
    a = ap.parse_args()
    try:
        sys.exit(a.fn(a))
    except NotThePuzzle as e:
        print("not read as the weighing puzzle:", e)
        sys.exit(2)


if __name__ == "__main__":
    main()
