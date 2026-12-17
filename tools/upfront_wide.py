#!/usr/bin/env python3
"""Paired, fixed-work experiment on training formulas. See plan/upfront-wide.md."""
import argparse
import csv
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path
import time

import live_ranking as pilot
import proof_gate
import short_resolution as sr
import upfront_clauses as early
from backbone_pilot import hashes

LOG = sr.ROOT / 'log/upfront-wide-2026-12-17'
COPY = LOG / 'private'
EXE = COPY / 'target/release/sat-solver'
SAMPLE = sr.ROOT / 'benchmarks/rl/upfront_sample_2026-12-17.tsv'
CAP = 65_536
LIMITS = {'main': 1_500_000_000, 'hard': 800_000_000}
SEEDS = (12, 13)
ARMS = ('plain', 'block')


def sample():
    if hashlib.sha256(SAMPLE.read_bytes()).hexdigest() != '91f70887aa5bcd24651c932eb768badeab88a6af99c58f9c5ff0df5d0642be7d':
        raise ValueError('changed sample')
    with SAMPLE.open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for r in rows:
        prefix = r['formula'][:7]
        if pilot.input_path(prefix).name != r['formula'] + '.cnf.xz':
            raise ValueError(('unexpected input', prefix))
        r['prefix'] = prefix
    return rows


def cases(lane):
    """Use the same core for both members of each pair. Cross the order on seed 13."""
    rows = sample()
    main = [r for r in rows if r['group'] == 'main']
    hard = [r for r in rows if r['group'] == 'hard']
    jobs = list(enumerate(main))
    if lane:
        jobs.reverse()
    for i, r in jobs:
        yield r, SEEDS[lane], (i + lane) % 2
    for i in range(lane, len(hard), 2):
        yield hard[i], SEEDS[0], (i // 2 + lane) % 2


def followup(family='sat03-nw'):
    """Additional seeds, reported separately at each formula's original limit."""
    rows = [r for r in sample() if r['family'] == family]
    for seed in range(14, 18):
        for i, r in enumerate(rows):
            yield r, seed, (i + seed) % 2


def directory(r, seed, arm):
    return LOG / f"{r['prefix']}-{seed}-{arm}"


def check_pair(path, proof, timeout, previous):
    """The same input and a byte-identical refutation need only one full check."""
    if previous is not None and matches(previous, proof):
        (proof.parent / 'verified_by').write_text(previous.name + '\n')
        return 'ok'
    return proof_gate.check_unsat(path, proof, timeout)


def matches(previous, proof):
    # Both directories are constructed from the same sample row and seed.
    # Include the preprocessing certificate and its derived clauses.
    if not (previous / 'elapsed').exists() or (previous / 'verified_by').exists():
        return False
    if float((previous / 'elapsed').read_text().split()[1]) < 120:
        return False
    return ('s UNSATISFIABLE' in (previous / 'out').read_text().splitlines()
            and proof.is_file() and hashes(proof) == hashes(previous / 'proof'))


def run(jobs):
    cores = os.sched_getaffinity(0)
    if len(cores) != 1:
        raise ValueError('pin the worker and its checkers to one core with taskset')
    signature = hashlib.sha256(EXE.read_bytes()).hexdigest()
    for r, seed, reverse in jobs:
        first, second = ARMS[::-1] if reverse else ARMS
        for arm in (first, second):
            dest = directory(r, seed, arm)
            if (dest / 'elapsed').exists():
                if (dest / 'binary').read_text().strip() != signature:
                    raise ValueError(('different executable', dest))
                continue
            # Reserve two solver slots across both workers on a shared host.
            while subprocess.check_output(['ps', '-e', '-o', 'comm=']).splitlines().count(b'sat-solver') > 30:
                time.sleep(2)
            print(time.strftime('%H:%M:%S'), 'start', dest.name, flush=True)
            dest.mkdir(exist_ok=True)
            (dest / 'binary').write_text(signature + '\n')
            (dest / 'verified_by').unlink(missing_ok=True)
            other = directory(r, seed, first) if arm == second else None
            sr.execute(EXE, pilot.input_path(r['prefix']), dest, arm, LIMITS[r['group']],
                       [f'--seed={seed}'], at=0, cap=CAP, check_timeout=3600,
                       check_refutation=lambda path, proof, t: check_pair(path, proof, t, other))


def read(r, seed, arm, signature, limit):
    dest = directory(r, seed, arm)
    if (dest / 'binary').read_text().strip() != signature:
        raise ValueError(('different executable', dest))
    row, clock, start, end, proof, added = pilot.read_run(r['prefix'], seed, arm, dest, limit, CAP)
    for key in ('samples', 'copies', 'sampling', 'sample_us', 'scored', 'first_unit_scored'):
        del row[key]
    source = dest / 'verified_by'
    if source.exists():
        other, = [directory(r, seed, a) for a in ARMS if a != arm]
        if (row['answer'] != 'UNSATISFIABLE' or other.name != source.read_text().strip()
                or not matches(other, proof)):
            raise ValueError(('different refutation', dest))
    row.update(verified_by=source.read_text().strip() if source.exists() else '',
               group=r['group'], family=r['family'])
    return row, clock, start, end, proof, added


def compare(r, seed, signature, match=False):
    limit = LIMITS[r['group']]
    plain, block = [read(r, seed, arm, signature, limit) for arm in ARMS]
    control, clock, start, end, proof, _ = plain
    trial, actual, point, window, trial_proof, added = block
    if len({control['answer'], trial['answer']} - {'UNKNOWN'}) > 1:
        raise ValueError(('contradiction', r, seed))
    if start or point:
        if (start.get('status') != 'plain' or start['added'] or start['generation']
                or any(start[k] != point[k] for k in ('at', 'decision', 'level', 'before', 'start'))
                or start['decision'] or start['at'] or start['level']):
            raise ValueError(('different start', r, seed))
        early.check_prefix(proof, trial_proof, point['start'])
        if point['status'] == 'ok':
            early.check_all(point)
        elif (point['status'] not in ('capacity', 'budget', 'size', 'memory')
              or point['added'] or point['end'] != point['start']):
            raise ValueError(('partial insertion or unexpected refusal', r, seed, point))
    if not added:
        charge = trial['generation']
        # If the scan took part of an exhausted budget, compare the exact
        # search against a control stopped that much earlier. This extra
        # diagnostic never replaces a measurement at the original limit.
        if charge and trial['answer'] == 'UNKNOWN':
            dest = directory(r, seed, 'matched')
            if match and not (dest / 'elapsed').exists():
                dest.mkdir(exist_ok=True)
                (dest / 'binary').write_text(signature + '\n')
                sr.execute(EXE, pilot.input_path(r['prefix']), dest, 'plain', limit - charge,
                           [f'--seed={seed}'], at=0, cap=CAP, check_timeout=3600)
            ref, clock, _, end, proof, _ = read(r, seed, 'matched', signature, limit - charge)
        else:
            ref = control
        adjusted = actual.copy()
        for key in ('ticks', 'work'):
            adjusted[key] -= charge
        if (ref['answer'] != trial['answer'] or adjusted != clock or window != end
                or hashes(proof) != hashes(trial_proof)):
            raise ValueError(('different search without insertion', r, seed))
    return control, trial


def summary(label, pairs):
    shared = [(a, b) for a, b in pairs if 'UNKNOWN' not in (a['answer'], b['answer'])]
    print(label, len(pairs), 'pairs,', len(shared), 'shared answers,',
          sum(b['added'] > 0 for _, b in pairs), 'pairs with insertions')
    for i, arm in enumerate(ARMS):
        rows = [p[i] for p in pairs]
        both = [p[i] for p in shared]
        solved = sum(r['answer'] != 'UNKNOWN' for r in rows)
        penalty = sum(2*r['limit'] if r['answer'] == 'UNKNOWN' else r['work'] for r in rows)
        print(arm, solved, 'solved, work PAR-2', penalty, 'common work', sum(r['work'] for r in both),
              'CPU', round(sum(float(r['cpu_s']) for r in both), 3),
              'elapsed', round(sum(float(r['wall_s']) for r in both), 3),
              'checks (all)', round(sum(float(r['check_wall_s']) for r in rows), 3))


def report(match, extra):
    if match and len(os.sched_getaffinity(0)) != 1:
        raise ValueError('pin the matched controls and checkers to one core')
    signature = hashlib.sha256(EXE.read_bytes()).hexdigest()
    jobs = followup(extra) if extra else (job for lane in (0, 1) for job in cases(lane))
    pairs = [compare(r, seed, signature, match) for r, seed, _ in jobs]
    pairs.sort(key=lambda p: (p[0]['family'], p[0]['formula'], p[0]['seed']))
    if extra:
        if len(pairs) != {'sat03-nw': 12, 'jkkk': 4}[extra]:
            raise ValueError('unexpected follow-up')
        summary('additional seeds', pairs)
        dest = LOG / ('upfront_repeats.tsv' if extra == 'sat03-nw' else 'upfront_jkkk.tsv')
    else:
        main = [p for p in pairs if p[0]['group'] == 'main']
        hard = [p for p in pairs if p[0]['group'] == 'hard']
        new = [p for p in main if p[0]['formula'][:7] not in early.LIMITS]
        if (len(main), len(new), len(hard)) != (84, 72, 8):
            raise ValueError('unexpected sample')
        summary('primary', main)
        summary('without gm28sparrc', [p for p in main if not p[0]['formula'].startswith('a708837')])
        summary('outside pilot', new)
        summary('hard', hard)
        for family in sorted({a['family'] for a, _ in main}):
            summary(family, [p for p in main if p[0]['family'] == family])
        dest = LOG / 'upfront_wide.tsv'
    with dest.open('w') as f:
        writer = csv.DictWriter(f, fieldnames=pairs[0][0].keys(), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        for p in pairs:
            writer.writerows(p)
    print(dest, len(pairs)*2, 'runs,', sum(b['added'] for _, b in pairs), 'verified insertions')


def test_match():
    """Change the proof, certificate and derived clauses independently."""
    with tempfile.TemporaryDirectory() as tmp:
        previous = Path(tmp) / 'previous'
        previous.mkdir()
        proof = Path(tmp) / 'proof'
        (previous / 'out').write_text('s UNSATISFIABLE\n')
        for suffix in ('', '.pbp', '.derived.cnf'):
            (previous / ('proof'+suffix)).write_bytes(b'abc')
            (proof.parent / ('proof'+suffix)).write_bytes(b'abc')
        assert not matches(previous, proof)
        (previous / 'elapsed').write_text('1 121')
        assert matches(previous, proof)
        for suffix in ('', '.pbp', '.derived.cnf'):
            f = proof.parent / ('proof'+suffix)
            f.write_bytes(b'xyz')
            assert not matches(previous, proof)
            f.unlink()
            assert not matches(previous, proof)
            f.write_bytes(b'abc')
        (previous / 'verified_by').write_text('other')
        assert not matches(previous, proof)
    print('OK, a missing file, changed proof or unchecked reference cannot match')


def test_capacity():
    """4,097 independent modules with one consequence each. Never keep just 4,096."""
    import re
    common = (sr.SOLVER / 'tests/common/mod.rs').read_text()
    flags = re.findall(r'"(--[^"]+)"', common.split('pub const STOCK_PATH:')[1].split('];')[0])
    n = 4097
    clauses = []
    edge = []
    for i in range(0, 5*n, 5):
        h, x, y, z, p = range(i+1, i+6)
        clauses.extend([[-h, x, z], [h, -y, z], [h, p]])
        edge.extend([x, y, z])
    clauses.append(edge)
    for cap in (4096, CAP):
        dest = LOG / f'test-bound-{cap}'
        dest.mkdir(exist_ok=True)
        path = dest / 'input.cnf'
        path.write_text(f'p cnf {5*n} {len(clauses)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
        text = sr.execute(EXE, path, dest, 'block', 0, flags + ['--plain', '--lucky=0'], at=0, cap=cap)
        point = sr.parameters(text, 'sr-start')
        assert point['distinct'] == n
        if cap < n:
            assert point['status'] == 'capacity' and not point['chosen'] and not point['added']
        else:
            early.check_all(point)
            assert point['added'] == n
    print('OK, the private build refuses the short limit and verifies all 4,097 at the wide limit')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    tasks = parser.add_subparsers(dest='task', required=True)
    tasks.add_parser('build')
    tasks.add_parser('followup').add_argument('--family', default='sat03-nw', choices=('sat03-nw', 'jkkk'))
    table = tasks.add_parser('report')
    table.add_argument('--match', action='store_true')
    table.add_argument('--followup', choices=('sat03-nw', 'jkkk'))
    tasks.add_parser('selftest')
    tasks.add_parser('run').add_argument('lane', type=int, choices=(0, 1))
    args = parser.parse_args()
    if not __debug__:
        parser.error('validation needs assertions enabled')
    sr.COPY, sr.LOG = COPY, LOG
    if args.task == 'build':
        sr.build(wide=True)
    elif args.task == 'report':
        report(args.match, args.followup)
    elif args.task == 'selftest':
        sr.selftest()
        test_capacity()
        test_match()
    else:
        run(followup(args.family) if args.task == 'followup' else cases(args.lane))


if __name__ == '__main__':
    main()
