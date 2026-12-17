#!/usr/bin/env python3
"""Live short clause insertion on six training formulas. See plan/live-clause-ranking.md."""
import argparse
import csv
import statistics
from functools import cache
from pathlib import Path

from backbone_pilot import hashes, input_path as training_path
import live_set
import short_resolution as sr

LOG = sr.ROOT / 'log/d96-37'
COPY = LOG / 'private'
LIMITS = {'3ec81fc': 800, 'a708837': 1400, '0876c51': 700,
          '546f8e0': 950, '09cd83e': 350, '6e13978': 125}
ARMS = ('stock', 'plain', 'scan-pairs', 'block', 'pairs')
SEEDS = (8, 9)
EXTENDED = (('546f8e0', 8), ('546f8e0', 9), ('09cd83e', 9))
input_path = cache(training_path)


def run(prefix, seed, arm):
    base, mode, limit = COPY, arm, LIMITS[prefix] * 1_000_000
    if arm == 'stock':
        base = sr.SOLVER
    elif arm == 'matched':
        mode = 'plain'
        limit = remaining(prefix, seed)
    elif arm == 'long-pairs':
        base, mode = LOG / 'extended', 'pairs'
    directory = LOG / f'{prefix}-{seed}-{arm}'
    return sr.execute(base / 'target/release/sat-solver', input_path(prefix), directory,
                      mode, limit, [f'--seed={seed}'])


def remaining(prefix, seed):
    """Repeat the control at exactly the search budget left after detection."""
    row = read(prefix, seed, 'scan-pairs')[0]
    if row['answer'] != 'UNKNOWN' or not row['generation']:
        raise ValueError(('expected a detection run stopped at its limit', prefix, seed))
    return row['limit'] - row['generation'] - row['sampling']


def pilot(seed, prefixes):
    for prefix in prefixes:
        for arm in (ARMS if seed == 8 else reversed(ARMS)):
            run(prefix, seed, arm)


def reproduce(earlier):
    """Check live insertion against the frozen seed 0 ranking before benchmarking."""
    out = sr.execute(COPY / 'target/release/sat-solver', input_path(sr.TARGET),
                     LOG / 'reproduce', 'pairs', 475_000_000, ['--seed=0'])
    from clause_ranking import signed
    scores = (earlier / 'scores').read_text().splitlines()
    expected = [tuple(map(signed, map(int, row.split()[1:4]))) for row in scores[:512]]
    if len(expected) != 512 or sr.additions(out) != expected:
        raise ValueError('insertion sequence differs from the old ranking')
    print('OK: same 512 clauses and order as the earlier replay')


def read(prefix, seed, arm):
    directory = LOG / f'{prefix}-{seed}-{arm}'
    limit = remaining(prefix, seed) if arm == 'matched' else LIMITS[prefix] * 1_000_000
    return read_run(prefix, seed, arm, directory, limit, cap=512)


def read_run(prefix, seed, arm, directory, limit, cap):
    """Read one validated run of the private short-clause experiment."""
    text = (directory / 'out').read_text()
    wall, check_wall = (directory / 'elapsed').read_text().split()
    proof = directory / 'proof'
    stats = live_set.read_solver_output(text)
    start = sr.parameters(text, 'sr-start')
    end = sr.parameters(text, 'sr-end')
    history = sr.parameters(text, 'sr-history')
    clock = sr.parameters(text, 'workclock')
    answer = stats['answer']
    if answer == 'UNKNOWN' and clock['work'] < limit:
        raise ValueError(('early stop', directory))
    if bool(start) != bool(end) or (not start and arm != 'stock' and clock['conflicts'] > 1000):
        raise ValueError(('missing checkpoint', directory))
    additions = sr.additions(text)
    if len(additions) != start.get('added', 0) or len(additions) > cap:
        raise ValueError(('insertion count', directory))
    if additions and 's DERIVATION' not in (directory / 'forward.log').read_text().splitlines():
        raise ValueError(('missing derivation', directory))
    if start and (arm.endswith('pairs') != bool(history)):
        raise ValueError(('missing history', directory))
    row = dict(formula=input_path(prefix).name.removesuffix('.cnf.xz'), seed=seed, arm=arm,
               answer=answer, limit=limit, work=clock['work'],
               cpu_s=sr.solver_resource(text, 'process-time', 'seconds'),
               wall_s=wall, check_wall_s=check_wall,
               peak_bytes=int(sr.solver_resource(text, 'maximum-resident-set-size', 'bytes')),
               proof_bytes=proof.stat().st_size, inserted_bytes=start.get('end', 0)-start.get('start', 0),
               final_conflicts=clock['conflicts'], final_decisions=clock['decisions'],
               search_ticks=clock['search_ticks'], status=start.get('status', 'stock' if arm == 'stock' else 'early'))
    for group, fields in [(start, 'at decision level before generation us blocks distinct existing skipped chosen added'),
                          (history, 'samples copies sampling sample_us scored'),
                          (end, 'decisions conflicts ticks propagations visits reads moves units clashes used')]:
        row.update({key: group.get(key, 0) for key in fields.split()})
    # Each sr-unit line records a distinct clause whose first use was a
    # propagation. Positive scores precede all zero scores in the insertion list.
    first = set()
    for line in text.splitlines():
        if line.startswith('c sr-unit '):
            index, decision, lit = map(int, line.split()[2:])
            if (not 0 <= index < len(additions) or index in first
                    or lit not in additions[index] or not 0 <= decision <= row['decisions']):
                raise ValueError(('bad first propagation', directory, line))
            first.add(index)
    if not 0 <= row['used'] - len(first) <= row['clashes']:
        raise ValueError(('first use count', directory))
    row.update(first_unit=len(first), first_unit_scored=sum(i < row['scored'] for i in first))
    return row, clock, start, end, proof, additions


def compare(prefix, seed, diagnostics=False):
    runs = {arm: read(prefix, seed, arm) for arm in ARMS}
    if diagnostics and (prefix, seed) in EXTENDED:
        runs['long-pairs'] = read(prefix, seed, 'long-pairs')
    answers = {r['answer'] for r, *_ in runs.values()} - {'UNKNOWN'}
    if len(answers) > 1:
        raise ValueError(('contradiction', prefix, seed))
    _, clock, start, end, proof, _ = runs['plain']
    if runs['stock'][1] != clock or hashes(runs['stock'][4]) != hashes(proof):
        raise ValueError(('instrumentation changed search', prefix, seed))
    matched = None
    for arm, (row, trial_clock, point, window, trial_proof, added) in runs.items():
        if arm not in ('stock', 'plain'):
            if bool(start) != bool(point):
                raise ValueError(('different checkpoint', prefix, seed, arm))
            if point:
                if (any(point[k] != start[k] for k in ('at', 'decision', 'level', 'start'))
                        or row['before'] - row['sampling'] != start['before']):
                    raise ValueError(('different initial search', prefix, seed, arm))
            if added:
                size = point['start']
                with proof.open('rb') as ref, trial_proof.open('rb') as trial:
                    if ref.read(size) != trial.read(size):
                        raise ValueError(('different proof prefix', prefix, seed, arm))
            else:
                # An earlier limit can change proof deletions during variable
                # elimination. Compare *all* bytes at the same search budget.
                ref_clock, ref_proof = clock, proof
                if row['answer'] == 'UNKNOWN':
                    if arm != 'scan-pairs' or prefix != sr.TARGET:
                        raise ValueError(('unmatched budget stop', prefix, seed, arm))
                    matched, ref_clock, _, ref_window, ref_proof, _ = read(prefix, seed, 'matched')
                    if matched['answer'] != 'UNKNOWN' or ref_window != end:
                        raise ValueError(('bad budget control', prefix, seed))
                adjusted = trial_clock.copy()
                for key in ('ticks', 'work'):
                    adjusted[key] -= row['sampling'] + row['generation']
                if window != end or adjusted != ref_clock or hashes(trial_proof) != hashes(ref_proof):
                    raise ValueError(('detection changed search', prefix, seed, arm))
        if row['status'] == 'ok' and arm in ('block', 'pairs', 'long-pairs') and row['chosen'] != len(added):
            raise ValueError(('incomplete insertion', prefix, seed, arm))
        if arm == 'scan-pairs' and added:
            raise ValueError(('detection added clauses', prefix, seed))
    scan, pairs = runs['scan-pairs'][0], runs['pairs'][0]
    if (any(scan[k] != pairs[k] for k in ('samples', 'copies', 'sampling', 'scored', 'chosen', 'status'))
            or scan['generation'] + 20*pairs['added'] != pairs['generation']):
        raise ValueError(('inconsistent selection', prefix, seed))
    queue_set, pair_set = runs['block'][-1], runs['pairs'][-1]
    if not diagnostics:
        for arm in ARMS:
            row = runs[arm][0]
            row.update(overlap=len(set(queue_set) & set(pair_set)), same_order=int(queue_set == pair_set))
            yield row
    if diagnostics and matched:
        matched.update(overlap='NA', same_order='NA')
        yield matched
    if 'long-pairs' in runs:
        row, long_clock, _, _, long_proof, longer = runs['long-pairs']
        if (pairs['status'] != 'budget' or row['sampling'] <= 8_000_000 or row['status'] != 'ok'
                or not longer or set(queue_set) != set(longer)):
            raise ValueError(('expected all eligible clauses in each ranking', prefix, seed))
        if queue_set == longer:
            queue, queue_clock, _, _, queue_proof, _ = runs['block']
            adjusted = long_clock.copy()
            for key in ('work', 'ticks'):
                adjusted[key] -= row['sampling'] + row['generation'] - queue['generation']
            if adjusted != queue_clock or hashes(long_proof) != hashes(queue_proof):
                raise ValueError(('same order changed search', prefix, seed))
        row.update(overlap=len(longer), same_order=int(queue_set == longer))
        yield row


def summary(rows, arms=ARMS):
    """Compare only the cases answered in every run when quoting ratios."""
    groups = {}
    for row in rows:
        groups.setdefault((row['formula'], row['seed']), {})[row['arm']] = row
    shared = [g for g in groups.values() if all(r['answer'] != 'UNKNOWN' for r in g.values())]
    print(len(shared), 'of', len(groups), 'formula/seed pairs answered by every arm')
    for arm in arms:
        arm_rows = [g[arm] for g in groups.values()]
        solved = sum(r['answer'] != 'UNKNOWN' for r in arm_rows)
        active = sum(r['added'] > 0 for r in arm_rows)
        print(arm, solved, 'answers,', active, 'runs with insertion')
        if not shared:
            continue
        for field in ('work', 'cpu_s', 'wall_s'):
            baseline = [float(g['plain'][field]) for g in shared]
            actual = [float(g[arm][field]) for g in shared]
            ratios = [a/b for a, b in zip(actual, baseline) if a > 0 and b > 0]
            if len(ratios) == len(shared):
                print(f'  {field} total {sum(actual):.3f}, geometric mean of ratios '
                      f'{statistics.geometric_mean(ratios):.4f}, '
                      f'lower {sum(x < 1 for x in ratios)}, higher {sum(x > 1 for x in ratios)}')


def report(diagnostics):
    rows = [row for prefix in LIMITS for seed in SEEDS for row in compare(prefix, seed, diagnostics)]
    dest = LOG / ('live_ranking_diagnostics.tsv' if diagnostics else 'live_ranking.tsv')
    with dest.open('w') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    print(dest, len(rows), 'rows,', sum(row['added'] for row in rows), 'verified insertions')
    if not diagnostics:
        summary(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='action', required=True)
    for name in ('build', 'build-long', 'selftest', 'report', 'diagnostics'):
        modes.add_parser(name)
    for name in ('match', 'extended'):
        modes.add_parser(name).add_argument('seed', type=int, choices=SEEDS)
    modes.add_parser('reproduce').add_argument('earlier', type=Path)
    trial = modes.add_parser('run')
    trial.add_argument('seed', type=int, choices=SEEDS)
    trial.add_argument('prefixes', nargs='+', choices=LIMITS)
    args = parser.parse_args()
    if not __debug__:
        parser.error('validation needs assertions enabled')
    sr.COPY, sr.LOG = COPY, LOG
    if args.action == 'run':
        pilot(args.seed, args.prefixes)
    elif args.action == 'reproduce':
        reproduce(args.earlier)
    elif args.action in ('report', 'diagnostics'):
        report(args.action == 'diagnostics')
    elif args.action == 'match':
        run(sr.TARGET, args.seed, 'matched')
    elif args.action == 'extended':
        for prefix, seed in EXTENDED:
            if seed == args.seed:
                run(prefix, seed, 'long-pairs')
    elif args.action == 'build-long':
        sr.COPY = LOG / 'extended'
        sr.build(extended_history=True)
    elif args.action == 'build':
        sr.build()
    else:
        sr.selftest()


if __name__ == '__main__':
    main()
