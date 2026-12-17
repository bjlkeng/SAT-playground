#!/usr/bin/env python3
"""Measure one round of short resolution in a private copy of Solver 13."""
import argparse
import csv
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

import live_set
import proof_gate

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / 'solver/13-kissat-rs'
LOG = ROOT / 'log/d96-36'
COPY = LOG / 'private'


def stage(copy):
    """Prepare the private solver and return the checked source patcher."""
    src = copy / 'src'
    shutil.copytree(SOLVER / 'src', src, dirs_exist_ok=True)
    shutil.copytree(SOLVER / 'tests/fixtures', copy / 'tests/fixtures', dirs_exist_ok=True)
    for f in ('Cargo.toml', 'Cargo.lock', 'tools/rl/policy_net.py', 'tools/policy_log.py'):
        (copy / f).parent.mkdir(exist_ok=True, parents=True)
        shutil.copy(SOLVER / f, copy / f)
    shutil.copy(ROOT / 'tools/short_resolution.rs', src)
    shutil.copy(ROOT / 'tools/clause_ranking.rs', src)

    def patch(module, old, new):
        path = src / (module + '.rs')
        text = path.read_text()
        if text.count(old) != 1:
            raise ValueError((path, old, text.count(old)))
        path.write_text(text.replace(old, new))

    patch('main', 'pub mod search;', 'pub mod search;\nmod short_resolution;\nmod clause_ranking;')
    patch('internal', 'pub struct Solver {',
          'pub struct Solver {\n    pub short: crate::short_resolution::Trial,')
    patch('room', '    Demand,\n}', '    Demand,\n    Short,\n}')
    patch('room', 'pub const STEPS: usize = 19;', 'pub const STEPS: usize = 20;')
    patch('room', '    "demand",\n];', '    "demand",\n    "short",\n];')
    patch('application', 'crate::internal::solve(solver)', '''crate::short_resolution::start(solver);
        let result = crate::internal::solve(solver);
        crate::short_resolution::stop(solver);
        result''')
    patch('search', 'crate::decide::decide(solver);', '''crate::short_resolution::before_decision(solver);
                if !terminated!(solver, search_terminated_1) {
                    crate::decide::decide(solver);
                }''')
    for step in ('reduce', 'probe', 'eliminate'):
        anchor = f'res = crate::{step}::{step}(solver);'
        patch('search', anchor, 'crate::short_resolution::stop(solver);\n                ' + anchor)
    for anchor in ('pub fn sparse_collect(solver: &mut Solver, compact: bool, start: Reference) {',
                   'pub fn dense_collect(solver: &mut Solver) {'):
        patch('collect', anchor, anchor + '\n    crate::short_resolution::stop(solver);')
    # Watch lists use two words per nonbinary clause. Only the second
    # word is its reference. Count even a visit skipped by a true blocker.
    anchor = 'tail = unsafe { *stack.add(p) };'
    patch('propsearch', anchor, anchor + '''
            if solver.short.watches(tail) {
                solver.short.visits += 1;
                if blocking_value <= 0 { solver.short.reads += 1; }
            }''')
    for anchor, event in [
            ('delay_watching_large(solver, replacement, other, ref_);', 'moves += 1'),
            ('res = Some(Conflict::Clause(ref_));', 'record(ref_, solver.statistics.decisions, None)'),
            ('crate::assign::fast_assign_reference(solver, other, ref_);',
             'record(ref_, solver.statistics.decisions, Some(other))')]:
        patch('propsearch', anchor,
              'if solver.short.watches(ref_) { solver.short.' + event + '; }\n                ' + anchor)
    return patch


def build(*, extended_history=False, wide=False):
    patch = stage(COPY)
    if wide:
        # Only the wider experiment uses a higher bound. Refuse a list
        # that cannot fit in full before attaching the first watch.
        patch('short_resolution', 'const MAX_ADD: usize = 4096;', 'const MAX_ADD: usize = 65_536;')
        patch('short_resolution', '    cost.scored = scored;', """    cost.scored = scored;
    if selected.len() > s.short.cap {
        return Err("capacity");
    }
    if s.short.add && cost.left < 20 * selected.len() as u64 {
        return Err("budget");
    }""")
    if extended_history:
        patch('short_resolution', 's.short.sampling + charge > 8_000_000',
              's.short.sampling + charge > 48_000_000')
    subprocess.run(['cargo', 'build', '--offline', '--locked', '--release', '-j1'],
                   cwd=COPY, check=True,
                   env=dict(os.environ, RUSTFLAGS='', CARGO_TARGET_DIR=str(COPY / 'target')))


TARGET = '3ec81fc'
ARMS = ('stock', 'plain', 'scan-block', 'block', 'scan-global', 'global', 'all-block')
# 2025 training instances only. All limits include the new operation.
LIMITS = {TARGET: 600_000_000, 'a708837': 1_000_000_000,
          '09cd83e': 250_000_000, '6e13978': 125_000_000}


def solver_resource(text, key, unit):
    line, = [line for line in text.splitlines() if line.startswith('c ' + key + ':')]
    words = line.split()
    return words[words.index(unit) - 1]


def parameters(text, label):
    lines = [line.split()[2:] for line in text.splitlines() if line.startswith('c ' + label + ' ')]
    if not lines:
        return {}
    fields, = lines
    return {key: int(v) if v.isdigit() else v for key, v in (item.split('=') for item in fields)}


def check_insertions(path, proof, text, *, timeout=240):
    """Check the actual proof through the new clauses, even on UNKNOWN."""
    start = parameters(text, 'sr-start')
    lines = [list(map(int, row.split()[2:])) for row in text.splitlines() if row.startswith('c sr-add ')]
    if len(lines) != start.get('added', 0) or any(len(row) != 6 for row in lines):
        raise ValueError('incomplete insertion record')
    if not lines:
        return
    # Require the proof to contain exactly these clauses in external numbers.
    with proof.open('rb') as f:
        prefix = f.read(start['end'])
    expected = bytearray()
    for *_, x, y, z in lines:
        expected.append(ord('a'))
        for l in (x, y, z):
            u = 2 * abs(l) + int(l < 0)
            while u >= 128:
                expected.append(128 | (u & 127))
                u >>= 7
            expected.append(u)
        expected.append(0)
    if prefix[start['start']:] != expected:
        raise ValueError('proof bytes disagree with inserted clauses')
    if len({live_set.key(row[3:]) for row in lines}) != len(lines):
        raise ValueError('duplicate insertion')
    with tempfile.TemporaryDirectory(dir=proof.parent) as tmp:
        cut = Path(tmp) / 'prefix'
        cut.write_bytes(prefix)
        pbp = Path(str(proof) + '.pbp')
        derived = Path(str(proof) + '.derived.cnf')
        if pbp.is_file():
            verdict, cnf = proof_gate.veripb_stage(path, pbp, derived, proof_gate.find_veripb(), timeout, tmp)
            if verdict or not cnf:
                raise ValueError(('bad structure proof', verdict))
        elif derived.exists():
            raise ValueError('derived clauses without a structure proof')
        else:
            cnf = Path(tmp) / 'input.cnf'
            with proof_gate.open_cnf(path) as src, cnf.open('wb') as dst:
                shutil.copyfileobj(src, dst)
        result = subprocess.run([proof_gate.find_drat_trim(), cnf, cut, '-f'], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        (proof.parent / 'forward.log').write_text(result.stdout)
        # drat-trim returns 1 for a verified prefix without an empty clause.
        if result.returncode not in (0, 1) or 's DERIVATION' not in result.stdout.splitlines():
            raise ValueError((proof, result.stdout[-400:]))


def execute(exe, path, directory, mode, limit, options, at=1000, cap=512, *, check_timeout=240,
            check_refutation=proof_gate.check_unsat):
    directory.mkdir(exist_ok=True, parents=True)
    env = {k: v for k, v in live_set.child_env().items() if not k.startswith('SHORT_')}
    if mode != 'stock':
        env.update(SHORT_MODE=mode, SHORT_AT=str(at), SHORT_CAP=str(cap))
    if limit:
        env['SAT_LIMIT_TICKS'] = str(limit)
    proof = directory / 'proof'
    for filename in ('out', 'elapsed', 'proof', 'proof.pbp', 'proof.derived.cnf', 'forward.log'):
        (directory / filename).unlink(missing_ok=True)
    start = time.monotonic()
    r = subprocess.run([exe, *options, path, proof], text=True, capture_output=True, env=env, timeout=240)
    elapsed = time.monotonic() - start
    pending = directory / 'unchecked'
    pending.write_text(r.stdout + r.stderr)
    start = time.monotonic()
    text = validate(path, directory, limit, r.returncode, check_timeout=check_timeout,
                    check_refutation=check_refutation)
    (directory / 'elapsed').write_text(f'{elapsed:.6f} {time.monotonic()-start:.6f}\n')
    return text


def validate(path, directory, limit, code, *, check_timeout=240,
            check_refutation=proof_gate.check_unsat):
    from backbone_pilot import check_sat
    pending = directory / 'unchecked'
    text = pending.read_text()
    stats = live_set.read_solver_output(text)
    answer = stats.get('answer')
    proof = directory / 'proof'
    if code != live_set.EXIT_OF.get(answer) or 'work' not in stats or 'split' in stats:
        raise ValueError((directory, code, stats, text[-500:]))
    if answer == 'SATISFIABLE':
        check_sat(path, text)
    elif answer == 'UNSATISFIABLE':
        if (check := check_refutation(path, proof, check_timeout)) != 'ok':
            raise ValueError((directory, check))
    elif not limit or stats['work'] < limit:
        raise ValueError(('early stop', stats))
    print(directory.name, answer, stats['work'], stats['conflicts'], flush=True)
    for line in text.splitlines():
        if line.startswith(('c sr-start ', 'c sr-end ')):
            print(line, flush=True)
    check_insertions(path, proof, text, timeout=check_timeout)
    pending.replace(directory / 'out')
    return text


def run(prefix, seed, arm):
    from backbone_pilot import input_path
    d = LOG / f'{prefix}-{seed}-{arm}'
    base = SOLVER if arm == 'stock' else COPY
    mode = 'block' if arm == 'all-block' else arm
    return execute(base / 'target/release/sat-solver', input_path(prefix), d, mode,
                   LIMITS[prefix], [f'--seed={seed}'], cap=4096 if arm == 'all-block' else 512)


def selftest():
    # Use the solver's own list for disabling early answers on the toy.
    common = (SOLVER / 'tests/common/mod.rs').read_text()
    flags = re.findall(r'"(--[^"]+)"', common.split('pub const STOCK_PATH:')[1].split('];')[0])
    options = flags + ['--plain', '--lucky=0']
    # h=1, x=2, y=3, z=4. The unit -6 simplifies the first parent.
    # Variable 5 can be private with h. The wide clause makes x,y,z visible.
    base = [[-1, 2, 4, 6], [1, -3, 4], [1, 5], [-6], [2, 3, 4, *range(7, 23)],
            [-2, 23], [-2, -23], [3, 24], [3, -24]]
    exe = COPY / 'target/release/sat-solver'
    for mode in ('block', 'global', 'pairs'):
        for name, extra in [('sat', []), ('unsat', [[-4, 25], [-4, -25]]),
                            ('exists', [[2, -3, 4]]), ('budget', []), ('memory', [])]:
            directory = LOG / f'test-{mode}-{name}'
            directory.mkdir(exist_ok=True, parents=True)
            path = directory / 'input.cnf'
            cs = base + extra
            path.write_text(f'p cnf 25 {len(cs)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cs))
            opts = options + (['--memlimit=128'] if name == 'memory' else [])
            out = execute(exe, path, directory, mode, 25 if name == 'budget' else 0, opts, at=0)
            start = parameters(out, 'sr-start')
            answer = live_set.read_solver_output(out)['answer']
            if name == 'budget':
                assert answer == 'UNKNOWN' and start['status'] == 'budget' and start['added'] == 0
            elif name == 'memory':
                assert answer == 'SATISFIABLE' and start['status'] == 'memory' and start['added'] == 0
            elif name == 'exists':
                assert answer == 'SATISFIABLE' and start['existing'] and start['added'] == 0
            else:
                assert answer == ('UNSATISFIABLE' if name == 'unsat' else 'SATISFIABLE')
                assert start['added'] == 1 and 'c sr-add 2 -3 4 2 -3 4' in out
                assert parameters(out, 'sr-end')['units'] >= 1
            if name == 'sat':
                # Flip z in both the insertion log and proof. The bytes agree
                # but the altered clause contradicts every model of the input.
                bad = directory / 'negative'
                bad.mkdir(exist_ok=True)
                changed = out.replace('c sr-add 2 -3 4 2 -3 4', 'c sr-add 2 -3 -4 2 -3 -4')
                (bad / 'proof').write_bytes(bytes([ord('a'), 4, 7, 9, 0]))
                (bad / 'forward.log').unlink(missing_ok=True)
                try:
                    check_insertions(path, bad / 'proof', changed)
                except ValueError:
                    assert 's NOT VERIFIED' in (bad / 'forward.log').read_text().splitlines()
                else:
                    raise AssertionError('checker accepted an incorrect consequence')
    print('OK: model, refutation, insertion proof, corrupt proof, duplicate, work and memory limits')


def additions(text):
    return [tuple(sorted(map(int, line.split()[2:5]), key=abs))
            for line in text.splitlines() if line.startswith('c sr-add ')]


def audit(directory):
    """Compare to the previous seed 0 study only after selecting and solving."""
    import module_census
    import module_trail
    n, cs = live_set.read_cnf(directory / '1000.cnf')
    old = {tuple(sorted(c, key=abs)) for c in cs if len(c) == 3}
    candidates = set()
    for inside, _, ids in module_census.blocks(n, cs, 8):
        candidates.update(c for c in module_trail.resolve(inside, [cs[i] for i in ids]) if len(c) == 3)
    saved = [(LOG / f'{TARGET}-0-{arm}/out').read_text() for arm in ('block', 'all-block')]
    small, full = map(additions, saved)
    if set(full) != candidates - old or small != full[:512]:
        raise ValueError('candidate set or ranking mismatch')
    true, choices, conflicts, mask = module_trail.read_trace(n, directory / '1000.trail')
    example = (2544, 47900, -47914)
    pos = full.index(example)
    for selected in (small, full):
        events = {c: module_trail.firing(c, true, mask) for c in selected}
        fired = sum(bool(bad or hits) for bad, hits in events.values())
        totals = module_trail.totals(events, choices, mask)
        print(len(selected), 'selected,', fired, 'would fire in', totals[2], 'states,',
              totals[5], 'decisions agreed,', totals[6], 'decisions opposed')
    bad, hits = module_trail.firing(example, true, mask)
    assert not bad and hits[47900] & (1 << 185) and choices[185] == -47900
    assert conflicts[185] == 1045 and conflicts[186] == 1046
    print('example rank', pos + 1)
    for line in saved[1].splitlines():
        if line.startswith(f'c sr-unit {pos} '):
            print('first use in live search', line)


def jobs():
    yield TARGET, 0, ('stock', 'plain', 'block', 'all-block')
    for seed in (2, 3):
        yield TARGET, seed, ARMS[:-1]
    for other in ('a708837', '09cd83e', '6e13978'):
        yield other, 2, ('plain', 'block', 'global')


def report():
    from backbone_pilot import hashes, input_path
    header = ('formula seed arm limit answer work final_conflicts final_decisions search_ticks '
              'status at decision level before generation us blocks parents pairs distinct existing '
              'skipped chosen added decisions conflicts ticks propagations visits reads moves units '
              'clashes used proof_bytes cpu_seconds peak_bytes').split()
    rows = []
    for prefix, seed, arms in jobs():
        formula = input_path(prefix).name.removesuffix('.cnf.xz')
        data = {}
        for arm in arms:
            d = LOG / f'{prefix}-{seed}-{arm}'
            text = (d / 'out').read_text()
            stats = live_set.read_solver_output(text)
            clock = parameters(text, 'workclock')
            start = parameters(text, 'sr-start')
            end = parameters(text, 'sr-end')
            if arm == 'stock':
                data[arm] = clock, hashes(d / 'proof')
                continue
            if arm == 'plain' and 'stock' in data and (clock, hashes(d / 'proof')) != data['stock']:
                raise ValueError(('recording changed search', d))
            if not start or not end:
                raise ValueError(('missed checkpoint', d))
            if start['status'] not in ('plain', 'ok') or start['added'] != len(additions(text)):
                raise ValueError(('incomplete generation', d))
            if start['added'] and 's DERIVATION' not in (d / 'forward.log').read_text().splitlines():
                raise ValueError(('missing derivation', d))
            if arm != 'plain':
                original = data['plain']
                for field in ('at', 'decision', 'level', 'before'):
                    if start[field] != original[field]:
                        raise ValueError(('different initial search', d, field))
                ordinary = LOG / f'{prefix}-{seed}-plain/proof'
                with ordinary.open('rb') as ref, (d / 'proof').open('rb') as trial:
                    size = (d / 'proof').stat().st_size if arm.startswith('scan-') else start['start']
                    if ref.read(size) != trial.read(size):
                        raise ValueError(('different proof prefix', d))
                if arm.startswith('scan-') and end != {k: original[k] for k in end}:
                    raise ValueError(('detection changed search window', d))
            if 'scan-' + arm in data:
                scan = data['scan-' + arm]
                if (start['added'] != scan['chosen'] or
                        start['generation'] != scan['generation'] + 20 * start['added']):
                    raise ValueError(('different selection cost', d))
            row = dict(formula=formula, seed=seed, arm=arm, limit=LIMITS[prefix],
                       answer=stats['answer'], work=clock['work'], final_conflicts=clock['conflicts'],
                       final_decisions=clock['decisions'], search_ticks=clock['search_ticks'],
                       proof_bytes=start['end']-start['start'],
                       cpu_seconds=solver_resource(text, 'process-time', 'seconds'),
                       peak_bytes=solver_resource(text, 'maximum-resident-set-size', 'bytes'),
                       **start, **end)
            if row['answer'] == 'UNKNOWN' and row['work'] < row['limit']:
                raise ValueError(('early stop', d))
            data[arm] = row
            rows.append([row[name] for name in header])
    dest = LOG / 'short_resolution.tsv'
    with dest.open('w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)
    print(dest, len(rows), 'rows')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='action', required=True)
    for name in ('build', 'selftest', 'report'):
        modes.add_parser(name)
    single = modes.add_parser('run')
    single.add_argument('prefix', choices=LIMITS)
    single.add_argument('seed', type=int)
    single.add_argument('arms', nargs='+', choices=ARMS)
    modes.add_parser('audit').add_argument('directory', type=Path)
    args = parser.parse_args()
    if args.action == 'run':
        allowed = next((arms for p, s, arms in jobs() if (args.prefix, args.seed) == (p, s)), ())
        if not set(args.arms) <= set(allowed):
            parser.error('outside the pilot')
        for arm in args.arms:
            run(args.prefix, args.seed, arm)
    elif args.action == 'audit':
        audit(args.directory)
    else:
        dict(build=build, selftest=selftest, report=report)[args.action]()


if __name__ == '__main__':
    main()
