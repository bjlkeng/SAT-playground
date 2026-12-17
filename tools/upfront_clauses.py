#!/usr/bin/env python3
"""Test all module consequences at the first decision. See plan/upfront-clauses.md."""
import argparse
import csv

import live_ranking as pilot
import short_resolution as sr
from backbone_pilot import hashes

LOG = sr.ROOT / 'log/upfront-2026-12-16'
LIMITS = pilot.LIMITS | {sr.TARGET: 1600, 'fbdca33': 250}
SEEDS = (10, 11)
FOLLOWUP = ('a708837', 'fbdca33')
EARLIER_SEEDS = (8, 9)
ARMS = ('stock', 'plain', 'block')
CAP = 4096
TIMING = {'early-512': (0, 512), 'late-all': (1000, CAP)}


def run(prefix, seed, arm):
    base = sr.SOLVER if arm == 'stock' else pilot.COPY
    dest = LOG / f'{prefix}-{seed}-{arm}'
    at, cap = TIMING.get(arm, (0, CAP))
    mode = 'block' if arm in TIMING else arm
    text = sr.execute(base / 'target/release/sat-solver', pilot.input_path(prefix), dest,
                      mode, LIMITS[prefix] * 1_000_000, [f'--seed={seed}'], at=at, cap=cap)
    if arm == 'block':
        check_all(sr.parameters(text, 'sr-start'))


def check_all(start):
    """A fixed storage bound is safe only when it did not cut the selection."""
    if (not start or start['status'] != 'ok' or start['at'] or start['decision']
            or start['level'] or start['skipped']
            or not start['added'] == start['chosen'] == start['distinct'] - start['existing']):
        raise ValueError(('incomplete or late insertion', start))


def read(prefix, seed, arm):
    cap = TIMING.get(arm, (0, CAP))[1]
    return pilot.read_run(prefix, seed, arm, LOG / f'{prefix}-{seed}-{arm}',
                          LIMITS[prefix] * 1_000_000, cap)


def check_prefix(proof, trial_proof, size):
    with proof.open('rb') as ref, trial_proof.open('rb') as other:
        expected = ref.read(size)
        if len(expected) != size or expected != other.read(size):
            raise ValueError(('different proof before insertion', trial_proof))


def compare(prefix, seed):
    runs = {arm: read(prefix, seed, arm) for arm in ARMS}
    stock, stock_clock, _, _, stock_proof, _ = runs['stock']
    plain, clock, start, end, proof, _ = runs['plain']
    trial, trial_clock, at, window, trial_proof, added = runs['block']
    if (plain['answer'] != stock['answer'] or clock != stock_clock
            or hashes(proof) != hashes(stock_proof)):
        raise ValueError(('instrumentation changed search', prefix, seed))
    if len({plain['answer'], trial['answer']} - {'UNKNOWN'}) > 1:
        raise ValueError(('contradiction', prefix, seed))
    check_all(at)
    if (start.get('status') != 'plain' or start['added'] or start['generation']
            or any(start[k] != at[k] for k in ('at', 'decision', 'level', 'before', 'start'))):
        raise ValueError(('different start', prefix, seed))
    check_prefix(proof, trial_proof, at['start'])
    if not added:
        # On these controls only the charge for detection should differ.
        adjusted = trial_clock.copy()
        for key in ('work', 'ticks'):
            adjusted[key] -= trial['generation']
        if adjusted != clock or window != end or hashes(trial_proof) != hashes(proof):
            raise ValueError(('search changed without insertion', prefix, seed))
    for row, *_ in runs.values():
        yield row


def timing(seed):
    """Complete the two insertion times by two selection sizes on gm28sparrc."""
    prefix = 'a708837'
    plain, _, _, _, proof, _ = read(prefix, seed, 'plain')
    _, _, first, _, _, full = read(prefix, seed, 'block')
    check_all(first)
    previous = sr.ROOT / 'benchmarks/rl/live_ranking_2026-12-16.tsv'
    with previous.open() as f:
        old = {r['arm']: r for r in csv.DictReader(f, delimiter='\t')
               if r['formula'] == plain['formula'] and int(r['seed']) == seed}
    fields = ('limit', 'work', 'final_decisions', 'final_conflicts')
    if any(int(old['plain'][k]) != plain[k] for k in fields):
        raise ValueError(('different control in earlier experiment', seed))
    for arm, (_, cap) in TIMING.items():
        row, _, start, _, trial_proof, added = read(prefix, seed, arm)
        reference = first if arm == 'early-512' else old['block']
        if (start['status'] != 'ok' or start['skipped'] or start['chosen'] != len(added)
                or any(int(reference[k]) != start[k] for k in
                       ('at', 'decision', 'level', 'before', 'distinct', 'existing'))):
            raise ValueError(('different candidates or insertion time', seed, arm))
        check_prefix(proof, trial_proof, start['start'])
        if arm == 'early-512':
            if len(added) != cap or added != full[:cap]:
                raise ValueError(('different initial selection', seed))
        elif len(added) != start['distinct'] - start['existing']:
            raise ValueError(('incomplete late insertion', seed))
        if len({plain['answer'], row['answer']} - {'UNKNOWN'}) > 1:
            raise ValueError(('contradiction', prefix, seed, arm))
        yield row


def report(group):
    if group == 'timing':
        rows = [row for seed in EARLIER_SEEDS for row in timing(seed)]
    else:
        prefixes, seeds = (FOLLOWUP, EARLIER_SEEDS) if group == 'followup' else (pilot.LIMITS, SEEDS)
        rows = [row for prefix in prefixes for seed in seeds for row in compare(prefix, seed)]
    for row in rows:
        for key in ('samples', 'copies', 'sampling', 'sample_us', 'scored', 'first_unit_scored'):
            del row[key]
    dest = LOG / f'upfront_{group}.tsv'
    with dest.open('w') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    print(dest, len(rows), 'runs,', sum(r['added'] for r in rows), 'verified insertions')
    if group == 'timing':
        return
    pilot.summary(rows, arms=ARMS)
    for arm in ARMS:
        runs = [r for r in rows if r['arm'] == arm]
        total = sum(2 * r['limit'] if r['answer'] == 'UNKNOWN' else r['work'] for r in runs)
        print(arm, 'work PAR-2 total', total)


def selftest():
    # The solver can return "ok" while keeping only the first CAP clauses.
    start = dict(status='ok', at=0, decision=0, level=0, skipped=0, distinct=CAP+1,
                 existing=1, chosen=CAP, added=CAP)
    check_all(start)
    check_all(dict(start, distinct=1, chosen=0, added=0))
    for change in (dict(distinct=CAP+2), dict(added=CAP-1), dict(status='budget'),
                   dict(at=1), dict(decision=1), dict(level=1), dict(skipped=1)):
        try:
            check_all(start | change)
        except ValueError:
            continue
        raise AssertionError(('accepted incomplete or late insertion', change))
    print('OK: complete insertion, no new clauses, truncation, timing and skipped candidates')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='action', required=True)
    modes.add_parser('selftest')
    group = modes.add_parser('report').add_mutually_exclusive_group()
    for name in ('followup', 'timing'):
        group.add_argument('--' + name, action='store_const', dest='group', const=name, default='clauses')
        modes.add_parser(name).add_argument('seed', type=int, choices=EARLIER_SEEDS)
    trial = modes.add_parser('run')
    trial.add_argument('seed', type=int, choices=SEEDS)
    trial.add_argument('prefixes', nargs='+', choices=pilot.LIMITS)
    args = parser.parse_args()
    if not __debug__:
        parser.error('validation needs assertions enabled')
    if args.action == 'selftest':
        selftest()
        return
    if args.action == 'report':
        report(args.group)
        return
    if args.action == 'timing':
        for arm in (TIMING if args.seed % 2 == 0 else reversed(TIMING)):
            run('a708837', args.seed, arm)
        return
    prefixes = FOLLOWUP if args.action == 'followup' else args.prefixes
    for prefix in prefixes:
        for arm in (ARMS if args.seed % 2 == 0 else reversed(ARMS)):
            run(prefix, args.seed, arm)


if __name__ == '__main__':
    main()
