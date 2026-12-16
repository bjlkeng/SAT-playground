#!/usr/bin/env python3
"""Time binary probing in a private Solver 13 copy. See plan/early-binary-probing.md."""
import argparse
from collections import Counter, namedtuple
import csv
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

import live_set
import module_census as mc

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
S = ROOT / 'solver/13-kissat-rs'
LOG = ROOT / 'log/d96-40'
COPY = LOG / 'private'
TARGET = '65f7145'


def build():
    src = COPY / 'src'
    shutil.copytree(S / 'src', src, dirs_exist_ok=True)
    for name in ('Cargo.toml', 'Cargo.lock'):
        shutil.copy(S / name, COPY)
    shutil.copy(TOOLS / 'backbone_trace.rs', src)
    snap = (TOOLS / 'module_trace.rs').read_text().split('#[derive(Default)]')[0]
    (src / 'snapshot.rs').write_text(snap.replace('fn snapshot(', 'pub fn snapshot(')
                                    .replace('use std::path::PathBuf;', ''))

    def patch(module, old, new, count=1):
        path = src / (module + '.rs')
        text = path.read_text()
        if text.count(old) != count:
            raise ValueError((path, old, text.count(old)))
        path.write_text(text.replace(old, new))

    def stage(module, statement, name, count=1):
        patch(module, statement, f'crate::backbone_trace::stage(solver, "{name}");\n'
              f'        {statement}\n        crate::backbone_trace::stage(solver, "search");', count)

    patch('main', 'pub mod search;', 'pub mod search;\nmod backbone_trace;\nmod snapshot;')
    patch('internal', 'pub struct Solver {',
          'pub struct Solver {\n    pub bb: crate::backbone_trace::Trace,')
    patch('application', 'crate::internal::solve(solver)', '''crate::backbone_trace::start(solver);
        let result = crate::internal::solve(solver);
        crate::backbone_trace::finish(solver);
        result''')
    patch('search', 'crate::decide::decide(solver);',
          'crate::backbone_trace::decision(solver);\n                crate::decide::decide(solver);')
    for name in ('reduce', 'eliminate'):
        stage('search', f'res = crate::{name}::{name}(solver);', name)
    stage('search', 'res = crate::preprocess::preprocess(solver);', 'preprocess')
    stage('preprocess', 'crate::fastel::fast_variable_elimination(solver);', 'fastel')
    for statement, name, count in [
            ('let _ = crate::congruence::congruence(solver);', 'congruence', 1),
            ('crate::substitute::substitute(solver, false);', 'substitute', 3),
            ('crate::substitute::substitute(solver, true);', 'substitute', 2),
            ('crate::backbone::binary_clauses_backbone(solver);', 'binary', 3),
            ('crate::vivify::vivify(solver);', 'vivify', 1),
            ('let _ = crate::sweep::sweep(solver);', 'sweep', 1),
            ('crate::transitive::transitive_reduction(solver);', 'transitive', 1),
            ('crate::factor::factor(solver);', 'factor', 2)]:
        stage('probe', statement, name, count)
    for name in ('congruence', 'sweep'):
        cond = f'if solver.options.preprocess{name if name == "congruence" else "weep"} != 0 {{'
        patch('probe', cond, cond + f'\n        crate::backbone_trace::stage(solver, "{name}");')
    # Only the "again" arm makes another call, after sweep but before factor.
    before = 'if solver.options.preprocessfactor != 0 {'
    patch('probe', before, '''if solver.bb.again && solver.options.preprocessbackbone != 0
        && !solver.inconsistent && solver.propagate == solver.trail.len() {
        solver.bb.again = false;
        crate::backbone_trace::stage(solver, "again");
        crate::backbone::binary_clauses_backbone(solver);
        crate::backbone_trace::stage(solver, "search");
    }
    ''' + before)
    patch('flags', 'solver.units.push(elit);',
          "crate::backbone_trace::event(solver, 'F', elit, 0);\n    solver.units.push(elit);")
    patch('flags', 'import.eliminated = true;',
          "import.eliminated = true;\n    crate::backbone_trace::event(solver, 'E', elit, 0);")
    # Reuse the role counter's equality detection in all three eliminators.
    for name in ('substitute', 'fastel', 'eliminate'):
        patch(name, 'if solver.roles.follow {',
              'if solver.roles.follow || solver.bb.file.is_some() {')
    patch('roles', 'let r = &mut solver.roles;\n    r.grow(ea.max(eb) + 1);',
          '''if solver.bb.file.is_some() {
        let target = if a > 0 { b } else { -b };
        crate::backbone_trace::event(solver, 'R', ea as i32, target);
        if !solver.roles.follow { return false; }
    }
    let r = &mut solver.roles;
    r.grow(ea.max(eb) + 1);''')
    # Change the initial probing order only. This call has no priorities
    # left from a previous probing round. Check that the signs are paired.
    schedule = 'schedule_backbone_candidates(solver, &mut candidates);'
    patch('backbone', schedule, schedule + """
    if solver.bb.negative && solver.preprocessing && solver.statistics.backbone_computations == 1 {
        assert_eq!(candidates.len() % 2, 0);
        for pair in candidates.chunks_exact_mut(2) {
            assert_eq!(pair[0] & 1, 0);
            assert_eq!(pair[0] ^ 1, pair[1]);
            pair.swap(0, 1);
        }
    }""")
    assign = 'backbone_assign(solver, probe, DECISION_REASON);'
    patch('backbone', assign, 'crate::backbone_trace::tried(solver, probe);\n                ' + assign)
    subprocess.run(['cargo', 'build', '--release', '--locked', '--offline', '-j1'],
                   cwd=COPY, env=dict(os.environ, RUSTFLAGS='', CARGO_TARGET_DIR=str(COPY / 'target')),
                   check=True)


# Use the same work limit for all arms of each formula. The two old seeds
# are for identifying the earlier misses and use their original limit.
PILOT = {TARGET: (850_000_000, (2, 3)), 'affe888': (700_000_000, (2,)),
         '09cd83e': (250_000_000, (2, 3)), '6e13978': (125_000_000, (2, 3))}
ARMS = ('plain', 'again', 'effort', 'negative')


def input_path(prefix):
    with (ROOT / 'benchmarks/rl/structure_2025.tsv').open() as f:
        stem, = [r['stem'] for r in csv.DictReader(f, delimiter='\t')
                 if r['stem'].startswith(prefix) and r['split'] == 'train']
    return ROOT / 'benchmarks/sat-comp-2025' / (stem + '.cnf.xz')


def check_sat(path, text):
    model = {int(l) for line in text.splitlines() if line.startswith('v ')
             for l in line.split()[1:] if int(l)}
    if any(-l in model for l in model):
        raise ValueError('inconsistent assignment')
    _, cs = live_set.read_cnf(path)
    if any(model.isdisjoint(c) for c in cs):
        raise ValueError('unsatisfied input clause')


def hashes(proof):
    result = []
    for suffix in ('', '.derived.cnf', '.pbp'):
        path = Path(str(proof) + suffix)
        if not path.is_file():
            result.append('-')
            continue
        with path.open('rb') as f:
            result.append(hashlib.file_digest(f, 'sha256').hexdigest())
    return result


def run(prefix, seed, arm):
    from proof_gate import check_unsat
    path = input_path(prefix)
    original = prefix == TARGET and seed in (0, 1)
    if original and arm != 'plain':
        raise ValueError('original seeds are for reproducing the defaults only')
    if not original and seed not in PILOT[prefix][1]:
        raise ValueError('seed outside pilot')
    d = LOG / f'{prefix}-{seed}-{arm}'
    d.mkdir(exist_ok=True, parents=True)
    env = {k: v for k, v in live_set.child_env().items() if not k.startswith('BACKBONE_')}
    proof = d / 'proof'
    for filename in ('events', 'proof', 'proof.pbp', 'proof.derived.cnf', 'held.cnf',
                     'external', 'probes', 'solver.log', 'targets'):
        (d / filename).unlink(missing_ok=True)
    binary = S if arm == 'stock' else COPY
    cmd = [binary / 'target/release/sat-solver', f'--seed={seed}']
    if arm != 'stock':
        env['BACKBONE_LOG'] = str(d)
    if prefix == TARGET and not original and arm in ('plain', 'negative'):
        env['BACKBONE_TRIALS'] = '1'
    if arm == 'negative':
        env['BACKBONE_NEGATIVE'] = '1'
    if arm == 'effort':
        cmd.append('--backboneeffort=25')
    elif arm == 'stress':
        cmd.append('--backboneeffort=80')
    elif arm == 'again':
        env['BACKBONE_AGAIN'] = '1'
    if original:
        cmd.append('--conflicts=12000')
        env['BACKBONE_SNAPSHOT'] = '1'
    else:
        env['SAT_LIMIT_TICKS'] = str(PILOT[prefix][0])
    r = subprocess.run(cmd + [path, proof], env=env, text=True,
                       capture_output=True, timeout=240)
    # Publish the log only after an answer and any proof have passed their checks.
    (d / 'unchecked.log').write_text(r.stdout + r.stderr)
    stats = live_set.read_solver_output(r.stdout)
    answer = stats.get('answer')
    if r.returncode != live_set.EXIT_OF.get(answer) or 'work' not in stats or 'split' in stats:
        raise ValueError((d, r.returncode, stats, r.stderr[-300:]))
    if answer == 'SATISFIABLE':
        check_sat(path, r.stdout)
    elif answer == 'UNSATISFIABLE':
        check = check_unsat(path, proof, 180)
        if check != 'ok':
            raise ValueError((d, check))
    elif ((original and stats['conflicts'] < 12000) or
          (not original and stats['work'] < PILOT[prefix][0])):
        raise ValueError((d, 'early UNKNOWN', stats))
    if original:
        with (ROOT / 'benchmarks/rl/module_controls_2026-12-16.tsv').open() as f:
            control, = [row for row in csv.DictReader(f, delimiter='\t')
                        if row['formula'].startswith(prefix) and int(row['seed']) == seed]
        if (hashes(proof) != [control[name + '_sha256'] for name in ('proof', 'derived', 'pbp')]
                or stats['work'] != int(control['work']) or stats['conflicts'] != int(control['conflicts'])):
            raise ValueError('recording changed the original run')
    (d / 'unchecked.log').replace(d / 'solver.log')
    print(d.name, answer, stats.get('conflicts'), stats['work'], flush=True)


def observed_units(d):
    """Find all unit consequences on the boundary, with original signs."""
    n, cs = live_set.read_cnf(d / 'held.cnf')
    names = [0] + list(map(int, (d / 'external').read_text().split()))
    assert len(names) == n + 1
    units = set()
    for inside, edge, ids in mc.blocks(n, cs, 8):
        t = mc.project(inside, edge, [cs[i] for i in ids])
        if not t:
            raise ValueError('unsatisfiable block at checkpoint')
        for v, mask in zip(edge, mc.masks(len(edge))[1]):
            if not t & mask:
                units.add(-v)
            elif not t & ~mask:
                units.add(v)
    binary = mc.Prop(n, (c for c in cs if len(c) == 2))
    if not all(binary.refutes([-l]) for l in units):
        raise ValueError('unit lacks independent binary proof')
    external = {names[abs(l)] if l > 0 else -names[-l] for l in units}
    if len(external) != len(units) or 0 in external:
        raise ValueError('ambiguous live variable number')
    return external


def targets():
    groups = []
    for seed in (0, 1):
        d = LOG / f'{TARGET}-{seed}-plain'
        found = observed_units(d)
        print(seed, len(found), 'units')
        (d / 'targets').write_text(''.join(f'{l}\n' for l in sorted(found, key=abs)))
        groups.append(found)
    print(len(set.intersection(*groups)), 'common')


Stage = namedtuple('Stage', 'name position conflicts decisions work search_ticks active units '
                           'calls ticks probes failed implied')
Fate = namedtuple('Fate', 'outcome phase conflict position work replaced')


def disposition(lit, changes):
    """An equality x = -y changes the sign sought for y."""
    seen = set()
    latest = -1
    while abs(lit) in changes:
        if abs(lit) in seen:
            raise ValueError('cyclic substitutions')
        seen.add(abs(lit))
        kind, val, stage, conflict, pos, ticks = changes[abs(lit)]
        if pos > latest:
            phase, count, latest, work = stage, conflict, pos, ticks
        if kind == 'R':
            lit = val if lit > 0 else -val
        else:
            result = 'gone' if kind == 'E' else 'fixed' if val == lit else 'opposite'
            return Fate(result, phase, count, latest, work, len(seen) > 1)
    return Fate('live', '-', -1, -1, -1, bool(seen))


def events(d, wanted):
    changes = {}
    stages = []
    # Stage counters are cumulative. A new stage ends its predecessor.
    with (d / 'events').open() as f:
        for position, line in enumerate(f):
            kind, *vals = line.split()
            if kind == 'S':
                phase = vals[0]
                stages.append(Stage(phase, position, *map(int, vals[1:])))
                continue
            a, b, c, work = map(int, vals)
            prev = changes.get(abs(a))
            # The solver first reports a replacement, then retires the
            # old number. Keep the signed replacement for the whole run.
            if prev and prev[0] == 'R' and kind == 'E':
                continue
            if prev or kind not in ('F', 'E', 'R'):
                raise ValueError(('reused external number', line, prev))
            changes[abs(a)] = (kind, a if kind == 'F' else b, phase, c, position, work)
    if stages[0].name != 'start' or stages[-1].name != 'end':
        raise ValueError('truncated recording')
    return stages, {lit: disposition(lit, changes) for lit in wanted}


def clock(d, filename='solver.log'):
    text = (d / filename).read_text()
    row, = [line for line in text.splitlines() if line.startswith('c workclock ')]
    return {k: int(v) for k, v in (item.split('=') for item in row.split()[2:])}


def paired_control(seed):
    plain, stock = [LOG / f'{TARGET}-{seed}-{arm}' for arm in ('plain', 'stock')]
    if (clock(plain) != clock(stock) or
            hashes(plain / 'proof') != hashes(stock / 'proof')):
        raise ValueError(f'recording changed seed {seed}')


def trials(d, wanted):
    values = list(map(int, (d / 'probes').read_text().split()))
    tried = set(values)
    return [len(values), len(wanted & tried), len({-l for l in wanted} & tried)]


def groups_from_files():
    return [set(map(int, (LOG / f'{TARGET}-{s}-plain/targets').read_text().split()))
            for s in (0, 1)]


def capture_root():
    """Export the circuit before and after the first binary pass, before sweeping."""
    LOG.mkdir(parents=True, exist_ok=True)
    for seed, name in [(2, 'root'), (3, 'after')]:
        path = LOG / f'{name}.cnf'
        path.unlink(missing_ok=True)
        cmd = [S / 'target/release/sat-solver', '--conflicts=0', f'--seed={seed}',
               '--preprocessweep=0', '--preprocessfactor=0']
        if name == 'root':
            cmd.append('--preprocessbackbone=0')
        r = subprocess.run(cmd + ['-o', path, input_path(TARGET), LOG / f'{name}.proof'],
                           env=live_set.child_env(), text=True, capture_output=True,
                           timeout=240, check=True)
        (LOG / f'{name}.log').write_text(r.stdout + r.stderr)
        stats = live_set.read_solver_output(r.stdout)
        if stats.get('answer') != 'UNKNOWN' or stats['conflicts'] or clock(LOG, f'{name}.log')['decisions']:
            raise ValueError(('expected stop before search', stats))


def replay_trials(p, order, values, wanted):
    """Replay a single conflict-free round. All successful trials stay assigned."""
    before = p.mark()
    previous = 0
    temporary = {}
    for i, lit in enumerate(values, 1):
        rank = order[abs(lit)]
        if rank <= previous or p.value(lit):
            raise ValueError(('unexpected trial order or assigned literal', i, lit))
        previous = rank
        k = p.mark()
        if not p.assume([lit]):
            raise ValueError(('failed trial', i, lit))
        for v in p.trail[k:]:
            if v in wanted:
                if order[abs(v)] <= rank:
                    raise ValueError(('target did not precede its turn', v, lit))
                temporary[v] = (i, lit)
    for v in wanted - temporary.keys():
        if p.value(v) or order[abs(v)] <= previous:
            raise ValueError(('unexpected skipped literal', v))
    p.undo(before)
    return temporary


def replay():
    groups = groups_from_files()
    common = set.intersection(*groups)
    if hashes(LOG / 'root.cnf')[0] != hashes(LOG / 'after.cnf')[0]:
        raise ValueError('binary pass changed the exported clauses')
    n, cs = live_set.read_cnf(LOG / 'root.cnf')
    p = mc.Prop(n, (c for c in cs if len(c) == 2))
    if p.root_conflict or p.root or not all(p.refutes([-v]) for v in set.union(*groups)):
        raise ValueError('missing binary proof before probing')
    print(len(common), 'common units proved before probing')
    names = (LOG / f'{TARGET}-0-plain/external').read_bytes()
    if names != (LOG / f'{TARGET}-1-plain/external').read_bytes():
        raise ValueError('different variable orders')
    order = {int(l): i for i, l in enumerate(names.split(), 1)}
    for arm in ('plain', 'negative'):
        trials = []
        for seed in PILOT[TARGET][1]:
            d = LOG / f'{TARGET}-{seed}-{arm}'
            stages, _ = events(d, set())
            first = next(s for s in stages if s.name == 'decision0')
            values = list(map(int, (d / 'probes').read_text().split()))
            if first.calls != 1 or first.failed or first.probes != len(values):
                raise ValueError(('need a single conflict-free pass', d))
            trials.append(values)
        if trials[0] != trials[1]:
            raise ValueError('different initial trial lists')
        temp = replay_trials(p, order, trials[0], common)
        print(arm, len(trials[0]), 'trials,', len(temp), 'temporary,',
              len(common) - len(temp), 'unassigned beyond cutoff, 252 from', temp.get(252))
    # Cross-check the signed consequences directly against the original formula.
    n, cs = live_set.read_cnf(input_path(TARGET))
    p = mc.Prop(n, cs)
    if p.root_conflict or any(p.value(v) or not p.refutes([-v]) for v in common):
        raise ValueError('missing proof on the input')
    if not p.assume(sorted(common)):
        raise ValueError('root conflict')
    print(p.mark() - p.root, 'additional root assignments on input including the units')


def report():
    groups = groups_from_files()
    common = set.intersection(*groups)
    # Use only names seen at both discovery seeds in fresh comparisons.
    rows, timing = [], []
    for prefix, (limit, seeds) in PILOT.items():
        stem = input_path(prefix).name.removesuffix('.cnf.xz')
        for seed in ((0, 1) + seeds if prefix == TARGET else seeds):
            old = seed < 2
            if prefix == TARGET and not old:
                paired_control(seed)
            wanted = (groups[seed] if old else common) if prefix == TARGET else set()
            for arm in (('plain',) if old else ARMS + (('stress',) if prefix == TARGET else ())):
                d = LOG / f'{prefix}-{seed}-{arm}'
                stats = live_set.read_solver_output((d / 'solver.log').read_text())
                last = clock(d)
                stages, fate = events(d, wanted)
                points = {s.name: s for s in stages if s.name.startswith('decision')}
                first = points['decision0']
                if stages[-1].work != last['work'] or stages[-1].conflicts != last['conflicts']:
                    raise ValueError(('stale recording', d))
                if any(x.outcome == 'opposite' for x in fate.values()):
                    raise ValueError(('opposite unit', d))
                before = ['-'] * 3
                if prefix == TARGET and not old and arm in ('plain', 'negative'):
                    before = trials(d, wanted)
                    if before[0] != first.probes:
                        raise ValueError(('incomplete probe list', d))

                # The exact decision can fall just after a checkpoint.
                fixed = [x for x in fate.values() if x.outcome == 'fixed']

                def reached(point):
                    return sum(x.position < point.position for x in fixed)

                counts = [reached(points[k]) if wanted and k in points else '-'
                          for k in ('decision0', 'decision1000', 'decision5000', 'decision10000')]
                row = [stem, seed, arm, '-' if old else limit, stats['answer'], last['work'],
                       last['conflicts'], last['decisions'], last['search_ticks'], last['backbone_ticks'],
                       first.work, first.ticks, first.units, stages[-1].units, len(wanted)] + counts
                row += [reached(stages[-1]) if wanted else '-', sum(x.replaced for x in fate.values())]
                row += before
                for k in ('decision5000', 'decision10000'):
                    row += [points[k].conflicts, points[k].work] if k in points else ['-', '-']
                for work in (685_000_000, 720_000_000):
                    row.append(sum(x.work <= work for x in fixed) if wanted and last['work'] >= work else '-')
                rows.append(row)
                for (outcome, phase, conflict, replaced), n in sorted(Counter(
                        (x.outcome, x.phase, x.conflict, x.replaced) for x in fate.values()).items()):
                    timing.append([seed, arm, len(wanted), outcome, phase, conflict, int(replaced), n])
    return rows, timing


def write_tables():
    rows, timing = report()
    names = ('formula seed arm limit answer work conflicts decisions search_ticks backbone_ticks '
             'first_work first_backbone_ticks first_units final_units tracked fixed_first fixed_1000 '
             'fixed_5000 fixed_10000 fixed_end replaced trials tried_same tried_opposite '
             'conflicts_5000 work_5000 conflicts_10000 work_10000 fixed_685m fixed_720m')
    for file, header, data in [('pilot', names, rows),
                               ('timing', 'seed arm tracked outcome phase conflicts replaced units', timing)]:
        path = LOG / f'backbone_{file}.tsv'
        with path.open('w') as f:
            w = csv.writer(f, delimiter='\t', lineterminator='\n')
            w.writerow(header.split())
            w.writerows(data)
        print(path, len(data), 'rows')


def selftest():
    changes = {1: ('R', -2, 'substitute', 2, 3, 8), 2: ('R', 3, 'substitute', 3, 5, 11),
               3: ('F', -3, 'binary', 5, 6, 18), 4: ('E', 0, 'eliminate', 9, 8, 21)}
    assert disposition(1, changes) == ('fixed', 'binary', 5, 6, 18, True)
    assert disposition(-1, changes).outcome == 'opposite'
    assert disposition(4, changes).outcome == 'gone'
    assert disposition(-5, changes).outcome == 'live'
    changes[5] = ('R', -3, 'substitute', 10, 12, 50)
    assert disposition(5, changes) == ('fixed', 'substitute', 10, 12, 50, True)
    p = mc.Prop(5, [(1, 2), (-1, 3), (2, -3), (-2, 4)])
    assert p.refutes([-4])
    assert replay_trials(p, range(6), [1], {4, 5}) == {4: (1, 1)}
    assert p.mark() == 0
    print('OK: signed replacements, fixed, opposite, eliminated, live and temporary')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='action', required=True)
    actions = dict(build=build, targets=targets, report=write_tables,
                   capture_root=capture_root, replay=replay, selftest=selftest)
    for name in actions:
        modes.add_parser(name)
    job = modes.add_parser('run')
    job.add_argument('prefix', choices=PILOT)
    job.add_argument('seed', type=int)
    job.add_argument('arms', choices=ARMS + ('stock', 'stress'), nargs='+')
    args = parser.parse_args()
    if args.action == 'run':
        for arm in args.arms:
            run(args.prefix, args.seed, arm)
    else:
        actions[args.action]()


if __name__ == '__main__':
    main()
