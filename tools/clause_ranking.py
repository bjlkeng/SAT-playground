#!/usr/bin/env python3
"""Rank short clauses from past assignments. See plan/clause-ranking.md."""
import argparse
import csv
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess

from backbone_pilot import hashes, input_path
import live_set
import module_census
import module_trail
import short_resolution as sr

LOG = sr.ROOT / 'log/d96-41'
COPY = LOG / 'private'
SEEDS = (0, 4, 5, 6, 7)
LIMIT = 3000
CAP = 512
DRAWS = 1024


def build():
    patch = sr.stage(COPY)
    for name in ('clause_ranking', 'module_trace'):
        shutil.copy(sr.ROOT / 'tools' / (name + '.rs'), COPY / 'src')
    patch('main', 'mod short_resolution;', 'mod short_resolution;\nmod clause_ranking;\nmod module_trace;')
    # Only the search on the input formula has short.enabled set.
    patch('short_resolution', 'enabled: bool,', 'pub(crate) enabled: bool,')
    patch('module_trace', 'if s.trace_main {', 'if s.short.enabled {')
    patch('module_trace', '[1000, 10000]', '[1000]')
    patch('short_resolution', 'pub struct Trial {',
          'pub struct Trial {\n    history: crate::clause_ranking::History,')
    patch('short_resolution', 'if s.statistics.conflicts < s.short.at {',
          '''if s.statistics.conflicts < s.short.at {
        s.short.history.sample(s.statistics.conflicts, s.statistics.decisions,
                               &s.values[..2 * s.vars as usize], &s.export_);''')
    # Preserve the generation timer, including queue sorting. Save the
    # candidates before the first observed decision. Do not insert or charge.
    patch('short_resolution', 'let mut count = 0;', 'let mut count = 0; let mut frozen = Vec::new();')
    patch('short_resolution', 'insert(s, &mut cost, &mut chosen)',
          '''assert!(!s.short.add && s.short.block);
            insert(s, &mut cost, &mut chosen)?;
            frozen = chosen;
            Ok(())''')
    patch('short_resolution', 'let end = crate::proof::flushed_bytes(s);',
          '''assert_eq!(status, "ok");
    s.short.history.freeze(&frozen, &s.export_);
    let end = crate::proof::flushed_bytes(s);''')
    patch('short_resolution', 't.ticks += cost.work;', '')
    patch('search', 'start_search(solver);',
          'start_search(solver);\n        let mut trace = crate::module_trace::Trace::start(solver);')
    for step in ('probe', 'reduce', 'eliminate'):
        anchor = f'res = crate::{step}::{step}(solver);'
        patch('search', anchor, 'trace.stop();\n                ' + anchor)
    patch('search', 'crate::decide::decide(solver);', '''trace.before(solver);
                    crate::decide::decide(solver);
                    trace.after(solver);''')
    patch('search', 'stop_search(solver);', 'trace.stop();\n        stop_search(solver);')
    subprocess.run(['cargo', 'build', '--offline', '--locked', '--release', '-j1'],
                   cwd=COPY, check=True,
                   env=dict(os.environ, RUSTFLAGS='', CARGO_TARGET_DIR=str(COPY / 'target')))


def record(seed, mode):
    directory = LOG / str(seed)
    directory.mkdir(exist_ok=True, parents=True)
    env = {k: v for k, v in live_set.child_env().items()
           if not k.startswith('SHORT_') and k != 'MODULE_TRACE'}
    if mode == 'trace':
        for f in ('history', 'scores', '1000.cnf', '1000.trail'):
            (directory / f).unlink(missing_ok=True)
        env.update(SHORT_MODE='scan-block', SHORT_AT='1000', SHORT_CAP='4096',
                   MODULE_TRACE=str(directory))
    base = COPY if mode == 'trace' else sr.SOLVER
    proof = directory / (mode + '.proof')
    out = directory / (mode + '.log')
    out.unlink(missing_ok=True)
    for suffix in ('', '.derived.cnf', '.pbp'):
        Path(str(proof) + suffix).unlink(missing_ok=True)
    cmd = [base / 'target/release/sat-solver', f'--seed={seed}', f'--conflicts={LIMIT}',
           input_path(sr.TARGET), proof]
    r = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=240)
    text = r.stdout + r.stderr
    stats = live_set.read_solver_output(text)
    if (r.returncode or stats.get('answer') != 'UNKNOWN' or stats.get('conflicts', 0) < LIMIT
            or 'split' in stats or not proof.stat().st_size):
        (directory / (mode + '.failed')).write_text(text)
        raise RuntimeError((cmd, r.returncode, stats, text[-500:]))
    out.write_text(text)
    print(seed, mode, stats['work'], sr.parameters(text, 'rank'), flush=True)


def signed(l):
    return (l // 2 + 1) * (-1 if l & 1 else 1)


def history_scores(rows, clause):
    """Independent count using signed variable numbers in the saved history."""
    pairs = units = 0
    for row in rows:
        a, b, c = (row[abs(l) - 1] * (1 if l > 0 else -1) for l in clause)
        if (a < 0) + (b < 0) + (c < 0) >= 2:
            pairs += 1
            units += int(0 in (a, b, c))
    return pairs, units


def rankings(directory, text, n, start):
    info = sr.parameters(text, 'rank')
    samples = [tuple(map(int, line.split()[2:])) for line in text.splitlines()
               if line.startswith('c rank-sample ')]
    assert 0 < len(samples) == info['samples'] <= min(64, info['copies'])
    assert all(d % 16 == 0 and 500 <= c < 1000 for d, c in samples)
    assert all(a + 16 == b and c <= e for (a, c), (b, e) in zip(samples, samples[1:]))
    assert 0 < start['decision'] - samples[-1][0] <= 16
    data = memoryview((directory / 'history').read_bytes()).cast('b')
    assert info['mapping_bytes'] == 4 * n
    assert len(data) == n * len(samples) == info['bytes'] // 2
    rows = [data[i:i+n] for i in range(0, len(data), n)]
    queue = [None] * start['chosen']
    ranked, pairs, units = [], {}, {}
    for line in (directory / 'scores').read_text().splitlines():
        i, a, b, c, score = map(int, line.split())
        assert 0 <= i < len(queue) and queue[i] is None
        clause = tuple(map(signed, (a, b, c)))
        assert len({abs(l) for l in clause}) == 3 and clause not in pairs
        queue[i] = clause
        ranked.append(clause)
        pairs[clause], units[clause] = history_scores(rows, clause)
        assert pairs[clause] == score
    assert len(queue) == len(ranked) >= CAP
    assert ranked == sorted(queue, key=lambda c: -pairs[c])
    return queue, ranked, pairs, units, samples


def audit(directory, n, clauses, queue, true):
    """Reconstruct every eligible candidate from the saved formula."""
    old = {tuple(sorted(c, key=abs)) for c in clauses if len(c) == 3}
    proposed = set()
    for inside, _, ids in module_census.blocks(n, clauses, 8):
        proposed.update(c for c in module_trail.resolve(inside, [clauses[i] for i in ids])
                        if len(c) == 3)
    eligible = {c for c in proposed - old if sum((true[l] | true[-l]) & 1 for l in c) <= 1}
    if eligible != set(queue):
        raise ValueError((directory, 'candidate set mismatch', len(eligible), len(queue)))


def summarize(selected, events, choices, mask):
    subset = {c: events[c] for c in selected if events[c][0] or events[c][1]}
    bad, opposed, states, forced, episodes, agree, opposite, _ = module_trail.totals(subset, choices, mask)
    # A two-parent resolvent cannot be false at a propagation fixpoint.
    assert not bad
    return dict(useful=len(subset), states=states, forced=forced, episodes=episodes,
                next=agree + opposite, opposite=opposite, opposed=opposed)


def samples(queue, ranked, scores, seed):
    """Uniform draws and random ties. Neither takes evaluation data."""
    # Only ties at the cutoff can affect the selected set.
    cutoff = scores[ranked[CAP - 1]]
    better = [c for c in ranked if scores[c] > cutoff]
    ties = [c for c in ranked if scores[c] == cutoff]
    uniform = random.Random(41000 + seed)
    tie = random.Random(42000 + seed)
    for _ in range(DRAWS):
        yield uniform.sample(queue, CAP), better + tie.sample(ties, CAP - len(better))


def distribution(results):
    # Order statistics of random draws on one fixed trace, not a confidence
    # interval over solver seeds or unseen instances.
    means = {}
    for k in results[0]:
        values = sorted(row[k] for row in results)
        means[k] = round(statistics.mean(values), 4)
        if k in ('useful', 'states', 'next'):
            i = len(values) // 40
            means[k + '_lo'], means[k + '_hi'] = values[i], values[-1-i]
    return means


def replay(seed):
    directory = LOG / str(seed)
    text = (directory / 'trace.log').read_text()
    base = (directory / 'stock.log').read_text()
    for arm, log in [('trace', text), ('stock', base)]:
        stats = live_set.read_solver_output(log)
        assert stats['answer'] == 'UNKNOWN' and stats['conflicts'] >= LIMIT
        assert (directory / (arm + '.proof')).stat().st_size > 0
    clock = sr.parameters(text, 'workclock')
    assert clock and clock == sr.parameters(base, 'workclock')
    assert hashes(directory / 'stock.proof') == hashes(directory / 'trace.proof')
    start, end = sr.parameters(text, 'sr-start'), sr.parameters(text, 'sr-end')
    assert start['status'] == 'ok' and start['at'] >= 1000 and not start['added']
    assert start['chosen'] == start['distinct'] - start['existing'] - start['skipped']
    n, clauses = live_set.read_cnf(directory / '1000.cnf')
    queue, ranked, pairs, units, history = rankings(directory, text, n, start)
    past_unit = sorted(queue, key=lambda c: -units[c])
    trail = directory / '1000.trail'
    true, choices, conflicts, mask = module_trail.read_trace(n, trail)
    assert len(choices) == end['decisions'] == 1024 and conflicts[0] == start['at']
    with trail.open() as f:
        assert int(next(f).split()[1]) == start['decision']
    module_trail.check_closed(clauses, true, mask)
    audit(directory, n, clauses, queue, true)
    events = {c: module_trail.firing(c, true, mask) for c in queue}

    def measure(selection):
        return summarize(selection, events, choices, mask)

    fixed = {'all': measure(queue), 'queue': measure(queue[:CAP]),
             'pairs': measure(ranked[:CAP]), 'past_unit': measure(past_unit[:CAP])}
    if seed == 0:
        assert fixed['all']['useful'] == 124 and fixed['queue']['useful'] == 6
        assert queue[1088] == (2544, 47900, -47914)
    uniform, random_ties = [], []
    for sample, tied in samples(queue, ranked, pairs, seed):
        uniform.append(measure(sample))
        random_ties.append(measure(tied))
    # Diagnostics after scoring. At selection, each eligible clause has
    # at most one assigned literal. The old rule takes false literals first.
    partial = [c for c in queue if any(true[-l] & 1 for l in c)]
    assert queue[:len(partial)] == partial
    common = dict(seed=seed, work=clock['work'], at=start['at'], decision=start['decision'],
                  first_conflict=history[0][1], last_conflict=history[-1][1],
                  conflict_counts=len({c for _, c in history}),
                  level=start['level'], skipped=start['skipped'], partial=len(partial),
                  partial_useful=sum(bool(events[c][1]) for c in partial),
                  candidates=len(queue), generation_us=start['us'], **sr.parameters(text, 'rank'),
                  pair_seen=sum(bool(v) for v in pairs.values()),
                  pair_useful=sum(bool(pairs[c] and events[c][1]) for c in queue),
                  unit_seen=sum(bool(v) for v in units.values()),
                  unit_useful=sum(bool(units[c] and events[c][1]) for c in queue),
                  cutoff=pairs[ranked[CAP-1]])
    for method, result in [*fixed.items(), ('uniform', distribution(uniform)),
                           ('random_ties', distribution(random_ties))]:
        print(seed, method, result, flush=True)
        yield dict(**common, method=method, selected=len(queue) if method == 'all' else CAP,
                   draws=DRAWS if method in ('uniform', 'random_ties') else 1, **result)


def report():
    rows = [row for seed in SEEDS for row in replay(seed)]
    dest = LOG / 'clause_ranking.tsv'
    with dest.open('w') as f:
        writer = csv.DictWriter(f, fieldnames=rows[-1].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    print(dest, len(rows), 'rows')


def selftest():
    # Clauses in queue order. The first was never close to propagating.
    quiet, example = (1, 2, 3), (1, -2, 3)
    past = [(-1, 1, 1), (-1, 1, 0), (0, 0, 0)]
    assert history_scores(past, quiet) == (0, 0)
    assert history_scores(past, example) == (2, 1)
    # Two consecutive decision states have x false, y true and z open.
    true = [0] * 9
    true[-1] = true[2] = 3
    events = {c: module_trail.firing(c, true, 3) for c in (quiet, example)}
    assert not summarize([quiet], events, [4, -3], 3)['states']
    assert summarize([example], events, [4, -3], 3) == dict(
        useful=1, states=2, forced=2, episodes=1, next=1, opposite=1, opposed=0)
    queue = list(range(2 * CAP))
    scores = {c: int(c < 3) for c in queue}
    for uniform, tied in samples(queue, queue, scores, 0):
        assert len(set(uniform)) == len(set(tied)) == CAP
        assert tied[:3] == [0, 1, 2]
    print('OK: signed pairs, satisfied third literal, repeat states, opposite choice, uniform draws and ties')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    for name in ('build', 'selftest', 'report'):
        modes.add_parser(name)
    for name in ('trace', 'stock'):
        command = modes.add_parser(name)
        command.add_argument('seed', type=int, nargs='+', choices=SEEDS)
    args = parser.parse_args()
    if not __debug__:
        parser.error('validation needs assertions enabled')
    if args.mode in ('trace', 'stock'):
        for seed in args.seed:
            record(seed, args.mode)
    else:
        dict(build=build, selftest=selftest, report=report)[args.mode]()


if __name__ == '__main__':
    main()
