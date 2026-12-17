#!/usr/bin/env python3
"""Check whether resolving two additions would improve propagation at the root."""
import argparse
from collections import Counter, defaultdict
import csv

import live_set
import upfront_wide as wide
from cnf_prop import Prop
from short_resolution import parameters


def resolve(added):
    """Find all (a or b or c), (a or b or -c) pairs."""
    seen = defaultdict(set)
    for clause in added:
        for pivot in clause:
            pair = live_set.key(x for x in clause if x != pivot)
            seen[pair].add(pivot)
    return {p for p, rest in seen.items() if any(-l in rest for l in rest)}


def direct_pairs(clauses, pairs):
    """Which candidates already have two complementary ternary parents?"""
    rest = defaultdict(set)
    for c in clauses:
        if len(c) != 3:
            continue
        a, b, d = sorted(c)
        for key, pivot in (((a, b), d), ((a, d), b), ((b, d), a)):
            if key in pairs:
                rest[key].add(pivot)
    return sum(any(-p in pivots for p in pivots) for pivots in rest.values())


def replay(data, live):
    """Apply the binary DRAT additions and deletions up to the insertion point."""
    lines = data.split(b'\0')
    if lines.pop():
        raise ValueError('incomplete proof prefix')
    for line in lines:
        if not line or line[0] not in b'ad':
            raise ValueError('unknown proof step')
        clause = []
        value = shift = 0
        for b in line[1:]:
            value |= (b & 127) << shift
            if b & 128:
                shift += 7
            else:
                if value < 2:
                    raise ValueError('invalid literal')
                clause.append(-(value >> 1) if value & 1 else (value >> 1))
                value = shift = 0
        if shift:
            raise ValueError('incomplete literal')
        key = live_set.key(clause)
        if line[0] == ord('a'):
            live[key] += 1
        elif live[key]:
            live[key] -= 1
        else:
            raise ValueError(('unmatched deletion', key))


def inspect(r, seed):
    d = wide.directory(r, seed, 'block')
    text = (d / 'out').read_text()
    added = [tuple(map(int, line.split()[5:])) for line in text.splitlines() if line.startswith('c sr-add ')]
    pairs = resolve(added)
    point = parameters(text, 'sr-start')
    if (len(added) != point.get('added', 0) or not (d / 'elapsed').exists()
            or any(len(c) != 3 or len(set(map(abs, c))) != 3 for c in added)):
        raise ValueError('missing or malformed additions')
    if not pairs:
        return
    wide.early.check_all(point)
    n, orig = live_set.read_cnf(wide.pilot.input_path(r['prefix']))
    live = Counter(map(live_set.key, orig))
    raw = len(pairs.intersection(live))
    direct_input = direct_pairs(live, pairs)
    del orig
    count = live_set.read_solver_output(text)['stage_clauses']
    if count is None:
        raise ValueError('ambiguous preprocessing output')
    if count:
        _, extra = live_set.read_cnf(d / 'proof.derived.cnf')
        if count > len(extra):
            raise ValueError('missing derived clauses')
        live.update(map(live_set.key, extra[:count]))
    with (d / 'proof').open('rb') as proof:
        prefix = proof.read(point['start'])
    if len(prefix) != point['start']:
        raise ValueError('short proof')
    replay(prefix, live)
    top = max(n, max(abs(l) for c in live for l in c))
    held = live_set.Held(set(), top, live, {})
    if held.refuted or any(not held.known(l) or held.p.value(l) for c in added for l in c):
        raise ValueError('all added literals must be live and open')
    direct = len(pairs & held.held_bin)
    direct_held = direct_pairs(held.left, pairs)
    checkable = sum(held.p.refutes([-a, -b]) for a, b in pairs)
    covered = sum(any(live_set.key(x for x in c if x != l) in pairs for l in c) for c in added)
    after = Prop(top, held.left + added)
    if after.root_conflict or any(not after.refutes([-a, -b]) for a, b in pairs):
        raise ValueError('new binary not justified by the two parent clauses')
    # Each binary gives two implications. Test each one from a fresh root.
    def missing(prop):
        result = set()
        for x, y in pairs:
            for a, b in ((-x, y), (-y, x)):
                forced = prop.implied([a])
                if forced is not None and b not in forced:
                    result.add((a, b))
        return result
    before, still = missing(held.p), missing(after)
    if not still <= before:
        raise ValueError('lost propagation after adding clauses')
    return dict(formula=r['formula'], seed=seed, added=len(added), binaries=len(pairs),
                in_input=raw, held=direct, direct_input=direct_input, direct_held=direct_held,
                checkable=checkable, subsumed=covered, directions=2*len(pairs),
                missing_before=len(before), missing_after=len(still))


def selftest():
    added = [(1, -2, 3), (1, -2, -3), (1, -2, 4), (1, -2, -4), (5, 6, 7)]
    pairs = resolve(added)
    assert pairs == {(-2, 1)} and direct_pairs(added, pairs) == 1
    prop = Prop(7, added)
    assert 1 not in prop.implied([2]) and prop.refutes([2, -1])
    assert 1 in Prop(7, added + list(pairs)).implied([2])
    live = Counter()
    replay(bytes([97, 2, 5, 128, 1, 0]), live)
    assert live == Counter({(-2, 1, 64): 1})
    replay(bytes([100, 128, 1, 5, 2, 0]), live)
    assert not +live
    for bad in (b'a', b'x\0', b'a\x80\0', b'd\x02\0'):
        try:
            replay(bad, Counter())
        except ValueError:
            continue
        raise AssertionError(bad)
    print('OK, complementary pairs, propagation, proof replay and invalid input')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selftest', action='store_true')
    if parser.parse_args().selftest:
        selftest()
        return
    rows = []
    for r in wide.sample():
        if r['group'] == 'main':
            row = inspect(r, 12)
            if row:
                rows.append(row)
    with (wide.LOG / 'upfront_binaries.tsv').open('w') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        print(*row.values())


if __name__ == '__main__':
    main()
