#!/usr/bin/env python3
"""Small CNF modules in the 2025 training set. Run 'selftest' or 'measure'.

A module contains all clauses incident to some private variables. All other
variables it uses stay visible, even if one has no other occurrence. Only
private variables are projected out. This tool never produces a SAT answer.
"""
import csv
import itertools
import random
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

from cnf_prop import Prop
from live_set import read_cnf
from rl_structure import normalize

ROOT = Path(__file__).resolve().parents[1] / 'benchmarks'
MAX_PRIVATE = 8


def sample():
    def rows(table):
        with open(ROOT / 'rl' / (table + '.tsv')) as f:
            yield from csv.DictReader(f, delimiter='\t')
    size = {r['stem']: int(r['clauses']) for r in rows('structure_2025')
            if r['split'] == 'train' and int(r['clauses']) <= 1_300_000}
    groups = {}
    for r in rows('readers_2026-12-14'):
        s = r['formula']
        if (r['year'], r['arm'], r['answer']) == ('2025', 'default', 'TIMEOUT') and s in size:
            key = s if r['family'] == 'singletons' else r['family']
            groups[key] = min(groups.get(key, (size[s], s)), (size[s], s))
    return [s for _, s in sorted(groups.values())]


def residual(path):
    n, raw = read_cnf(path)
    clauses = [c for c in map(normalize, raw) if c is not None]
    del raw
    p = Prop(n, clauses)
    assert not p.root_conflict
    if p.trail:
        clauses = [tuple(l for l in c if not p.value(l)) for c in clauses
                   if not any(p.value(l) == 1 for l in c)]
    return n, clauses, p


def blocks(n, clauses, width):
    """Grow disjoint sets of clauses. Limit the boundary at each step."""
    occ = [[] for _ in range(n + 1)]
    for i, c in enumerate(clauses):
        for l in c:
            occ[abs(l)].append(i)
    # No seed or later addition can have more than width + MAX_PRIVATE - 1
    # neighbors. Drop such variables before storing large adjacency sets.
    nbr = {}
    for v, ids in enumerate(occ):
        if not ids:
            continue
        near = set()
        for i in ids:
            # A long learned clause can have tens of thousands of literals.
            # Stop inside it too, since we visit it once per variable.
            for l in clauses[i]:
                near.add(abs(l))
                if len(near) > width + MAX_PRIVATE:
                    break
            if len(near) > width + MAX_PRIVATE:
                break
        else:
            near.remove(v)
            nbr[v] = near
    protected = set()
    for v in sorted(nbr, key=lambda x: (len(nbr[x]), x)):
        if v in protected or len(nbr[v]) > width:
            continue
        inside, edge = {v}, nbr[v].copy()
        while len(inside) < MAX_PRIVATE:
            best = None
            for u in edge:
                if u in protected or u not in nbr:
                    continue
                ext = ((edge | nbr[u]) - inside) - {u}
                if len(ext) <= width and (best is None or (len(ext), u) < best[:2]):
                    best = len(ext), u, ext
            if best is None:
                break
            _, u, edge = best
            inside.add(u)
        if len(inside) >= 2:
            protected.update(inside | edge)
            ids = sorted({i for u in inside for i in occ[u]})
            yield sorted(inside), sorted(edge), ids


@lru_cache(None)
def masks(n):
    """One bit per assignment. Variable zero changes fastest."""
    full = (1 << (1 << n)) - 1
    pos = [full // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]
    return full, pos


def table(variables, clauses):
    full, pos = masks(len(variables))
    bits = dict(zip(variables, pos))
    allowed = full
    for c in clauses:
        ok = 0
        for l in c:
            ok |= bits[l] if l > 0 else full ^ bits[-l]
        allowed &= ok
    return allowed


def project(inside, edge, cs):
    t = table(edge + inside, cs)
    for k in reversed(range(len(edge), len(edge) + len(inside))):
        t = (t | (t >> (1 << k))) & masks(k)[0]
    return t


@lru_cache(32768)
def primes(n, t):
    """All prime implicates with local numbers 1..n, and rows they exclude."""
    if t == 0:
        return [((), masks(n)[0])]
    if t == masks(n)[0]:
        return []
    shift = 1 << (n - 1)
    lo, hi = t & masks(n - 1)[0], t >> shift
    out = [(c, b | (b << shift)) for c, b in primes(n - 1, lo | hi)]
    if lo != hi:
        # A literal is essential iff dropping it admits a counterexample.
        out.extend((c + (n,), b) for c, b in primes(n - 1, lo) if b & hi)
        out.extend((c + (-n,), b << shift) for c, b in primes(n - 1, hi) if b & lo)
    return out


@lru_cache(8192)
def summary(n, t):
    """Greedy exact CNF cover and reduced ordered BDD size, excluding terminals."""
    nodes = set()

    def visit(k, f):
        if not k or (k, f) in nodes:
            return
        lo, hi = f & masks(k - 1)[0], f >> (1 << (k - 1))
        visit(k - 1, lo)
        if lo != hi:
            nodes.add((k, f))
            visit(k - 1, hi)

    visit(n, t)
    missing, cover = masks(n)[0] ^ t, []
    while missing:
        c, b = max(primes(n, t), key=lambda cb: ((cb[1] & missing).bit_count(), -len(cb[0])))
        assert b & missing
        missing &= ~b
        cover.append(c)
    assert table(list(range(1, n + 1)), cover) == t
    return cover, len(nodes)


def lift(c, edge):
    return tuple(edge[abs(l)-1] if l > 0 else -edge[-l-1] for l in c)


@lru_cache(8192)
def outputs(n, t):
    """Does some choice of k visible inputs give all 2^k rows exactly once?"""
    rows = t.bit_count()
    if not rows or rows & (rows - 1):
        return 0
    count = n - (rows.bit_length() - 1)
    full, pos = masks(n)
    for cols in itertools.combinations(range(n), count):
        a = t
        for i in cols:
            b = (a | (a >> (1 << i))) & ~pos[i]
            a = b | (b << (1 << i))
        if a == full:
            return count
    return 0


def probe(p, edge, t):
    """Do all minimal conflicts propagate? Do all their unit cases propagate?"""
    conflict = forced = False
    for c, _ in primes(len(edge), t):
        a = [-l for l in lift(c, edge)]
        if not conflict and not p.refutes(a):
            conflict = True
        if not forced:
            for j, l in enumerate(a):
                mark = p.mark()
                if p.assume(a[:j] + a[j+1:]) and p.value(-l) != 1:
                    forced = True
                p.undo(mark)
                if forced:
                    break
        if conflict and forced:
            break
    return conflict, forced


FIELDS = ('blocks private removed replacement bdd_nodes smaller saved total_free '
          'nontrivial single_output multi_output tested missed_conflict missed_unit').split()


def measure(stem, n, cs, p, width):
    stats = Counter()
    candidates = []
    for inside, edge, ids in blocks(n, cs, width):
        t = project(inside, edge, [cs[i] for i in ids])
        cover, nodes = summary(len(edge), t)
        stats.update(blocks=1, private=len(inside), removed=len(ids),
                     replacement=len(cover), bdd_nodes=nodes,
                     smaller=int(len(cover) < len(ids)), saved=max(0, len(ids)-len(cover)))
        if not cover:
            stats['total_free'] += 1
        else:
            k = outputs(len(edge), t)
            stats.update(single_output=int(k == 1), multi_output=int(k >= 2))
            candidates.append((edge, t))
    stats['nontrivial'] = len(candidates)
    for edge, t in random.Random(17).sample(candidates, min(128, len(candidates))):
        conflict, forced = probe(p, edge, t)
        stats.update(tested=1, missed_conflict=int(conflict), missed_unit=int(forced))
    return [stem, width, len(cs)] + [stats[f] for f in FIELDS]


def toy():
    """h = x xor y, k = h xor y, z = k, w = h xor x."""
    def xor(a, b, c):
        return [(a, b, -c), (a, -b, c), (-a, b, c), (-a, -b, -c)]
    return xor(1, 2, 3) + xor(3, 2, 4) + [(-4, 5), (4, -5)] + xor(3, 1, 6)


def selftest():
    cs = toy()[:-4]
    t = project([3, 4], [1, 2, 5], cs)
    assert t == table([1,2,5], [(1,-5), (-1,5)])
    assert probe(Prop(5, cs), [1,2,5], t) == (True, True)
    assert summary(3, t)[1] == 3
    assert outputs(3, t) == 1 and outputs(3, 129) == 2 and outputs(3, 7) == 0
    # A second output w = h xor x gives z = x and w = y.
    cs = toy()
    t = project([3, 4], [1, 2, 5, 6], cs)
    assert t == table([1,2,5,6], [(1,-5), (-1,5), (2,-6), (-2,6)])
    assert len(summary(4, t)[0]) == 4 and outputs(4, t) == 2
    assert not Prop(6, cs).refutes([1, -5])
    # Check disjointness and projection against direct model enumeration.
    rng = random.Random(1)
    for _ in range(100):
        cnf = [tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, 9), 2))
               for _ in range(10)]
        seen = set()
        for inside, edge, ids in blocks(8, cnf, 4):
            assert seen.isdisjoint(ids)
            seen.update(ids)
            assert ids == [i for i, c in enumerate(cnf) if set(map(abs, c)).intersection(inside)]
            sub = [cnf[i] for i in ids]
            assert set(edge + inside) == {abs(l) for c in sub for l in c}
            expected = 0
            for values in itertools.product((False, True), repeat=len(edge + inside)):
                m = dict(zip(edge + inside, values))
                if all(any(m[abs(l)] == (l > 0) for l in c) for c in sub):
                    expected |= 1 << sum(1 << i for i, v in enumerate(edge) if m[v])
            assert project(inside, edge, sub) == expected
    # Exhaust every relation of up to three variables. Check minimality,
    # completeness and the blocking rows independently of the recursion.
    for n in range(4):
        vs = list(range(1, n + 1))
        clauses = [tuple(v * s for v, s in zip(vs, signs) if s)
                   for signs in itertools.product((-1, 0, 1), repeat=n)]
        for t in range(1 << (1 << n)):
            valid = {c: masks(n)[0] ^ table(vs, [c]) for c in clauses if t & ~table(vs, [c]) == 0}
            assert dict(primes(n, t)) == {c: b for c, b in valid.items()
                                          if all(c[:i]+c[i+1:] not in valid for i in range(len(c)))}
            summary(n, t)
    print('OK: two XOR examples, 100 random CNFs and all 278 relations of 0 to 3 variables')


if __name__ == '__main__':
    if sys.argv[1:] == ['selftest']:
        selftest()
    elif sys.argv[1:] == ['measure']:
        w = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
        w.writerow(['formula', 'width', 'residual'] + FIELDS)
        for s in sample():
            print(s, file=sys.stderr, flush=True)
            nv, clauses, prop = residual(ROOT / 'sat-comp-2025' / (s + '.cnf.xz'))
            for width in (6, 8):
                w.writerow(measure(s, nv, clauses, prop, width))
                sys.stdout.flush()
            del clauses, prop
    else:
        sys.exit(__doc__)
