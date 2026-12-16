#!/usr/bin/env python3
"""Test projected clauses at real decisions. See plan/cnf-modules.md.

Run build once, then record SEED [PREFIX...] and analyse SEED [PREFIX...].
The shipped solver must already be built. The observer, proofs and traces
stay in the local log directory. Run selftest for the hand examples.
"""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import live_set
import module_census as mc

HERE = Path(__file__).resolve().parent
SOLVER = HERE.parent / 'solver/13-kissat-rs'
LOG = HERE.parent / 'log/module-trail-2026-12-16'
COPY = LOG / 'instrumented'
POINTS = (1000, 10000)
LIMIT = 12000
PREFIXES = ('3ec81fc', 'affe888', '207ebdf', '65f7145', '72cec28', 'de8988')


def build():
    """Add a read-only observer to a private copy. Never edit the solver."""
    src = COPY / 'src'
    shutil.copytree(SOLVER / 'src', src, dirs_exist_ok=True)
    for f in ('Cargo.toml', 'Cargo.lock'):
        shutil.copy(SOLVER / f, COPY)
    shutil.copy(HERE / 'module_trace.rs', src)

    def insert(module, anchor, text):
        file = src / (module + '.rs')
        body = file.read_text()
        assert body.count(anchor) == 1, (module, anchor)
        file.write_text(body.replace(anchor, text))

    insert('main', 'pub mod search;', 'pub mod search;\nmod module_trace;')
    insert('internal', 'pub struct Solver {', 'pub struct Solver {\n    pub trace_main: bool,')
    solve = 'crate::internal::solve(solver)'
    insert('application', solve, 'solver.trace_main = true;\n        ' + solve)
    insert('search', 'start_search(solver);',
           'start_search(solver);\n        let mut trace = crate::module_trace::Trace::start(solver);')
    for cond in ('reduce::reducing', 'probe::probing', 'eliminate::eliminating'):
        start = 'else if crate::' + cond + '(solver) {'
        insert('search', start, start + '\n                trace.stop();')
    insert('search', 'crate::decide::decide(solver);',
           'trace.before(solver);\n                crate::decide::decide(solver);\n                trace.after(solver);')
    insert('search', 'stop_search(solver);', 'trace.stop();\n        stop_search(solver);')
    subprocess.run(['cargo', 'build', '--offline', '--locked', '--release', '-j1'],
                   check=True, cwd=COPY, env=dict(os.environ, RUSTFLAGS='', CARGO_TARGET_DIR=str(COPY / 'target')))


def inputs():
    with (mc.ROOT / 'rl/structure_2025.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for prefix in PREFIXES:
        row, = [r for r in rows if r['stem'].startswith(prefix) and r['split'] == 'train']
        yield prefix, row['stem'], int(row['clauses'])


def run_pair(directory, stem, seed):
    path = mc.ROOT / 'sat-comp-2025' / (stem + '.cnf.xz')
    directory.mkdir(parents=True, exist_ok=True)
    for point in POINTS:
        for ext in ('cnf', 'trail'):
            (directory / f'{point}.{ext}').unlink(missing_ok=True)
    results = []
    for name, base in [('trace', COPY), ('control', SOLVER)]:
        env = live_set.child_env()
        if name == 'trace':
            env['MODULE_TRACE'] = str(directory)
        proof = directory / (name + '.proof')
        files = [proof, Path(str(proof) + '.derived.cnf'), Path(str(proof) + '.pbp')]
        for f in files:
            f.unlink(missing_ok=True)
        r = subprocess.run([base / 'target/release/sat-solver', f'--seed={seed}',
                            f'--conflicts={LIMIT}', path, proof], env=env,
                           text=True, capture_output=True, timeout=300)
        (directory / (name + '.log')).write_text(r.stdout + r.stderr)
        stats = live_set.read_solver_output(r.stdout)
        if (r.returncode != 0 or stats.get('answer') != 'UNKNOWN' or
                stats.get('conflicts', 0) < LIMIT or 'work' not in stats or 'split' in stats):
            raise RuntimeError((directory, name, r.returncode, stats, r.stderr[-400:]))
        hashes = []
        for f in files:
            if f.exists():
                with f.open('rb') as data:
                    hashes.append(hashlib.file_digest(data, 'sha256').hexdigest())
            else:
                hashes.append('-')
        assert proof.stat().st_size
        decisions, = [int(line.split()[2]) for line in r.stdout.splitlines()
                      if line.startswith('c decisions:')]
        results.append((stats, decisions, hashes))
    if results[0] != results[1]:
        raise RuntimeError(('search changed', results))
    print(stem, seed, stats['work'], decisions, *hashes, sep='\t', flush=True)


def read_trace(n, path):
    """Bit j in true[l] means that l was true before decision j."""
    true = [0] * (2 * n + 1)
    choices = []
    conflicts = []
    first = None
    with path.open() as f:
        for i, line in enumerate(f):
            conflict, decision, _level, *delta, choice = map(int, line.split())
            if first is None:
                first = decision
            assert first + i == decision and 1 <= abs(choice) <= n
            for lit in delta:
                assert 1 <= abs(lit) <= n
                true[lit] ^= -1 << i
            choices.append(choice)
            conflicts.append(conflict)
    full = (1 << len(choices)) - 1
    assert full
    for v in range(1, n + 1):
        true[v] &= full
        true[-v] &= full
        assert not true[v] & true[-v]
    for i, l in enumerate(choices):
        assert not (true[l] | true[-l]) & (1 << i)
    return true, choices, conflicts, full


def check_closed(clauses, true, full):
    """Each clause must be satisfied or have at least two open literals."""
    for c in clauses:
        none = full
        one = 0
        for l in c:
            one = (one & true[-l]) | (none & ~(true[l] | true[-l]))
            none &= true[-l]
            if not (one | none):
                break
        assert not (none | one), (c, 'unpropagated clause', (none | one).bit_count())


def firing(c, true, full):
    """Return masks for conflicts and for propagation of each literal."""
    prefix = [full]
    for l in c:
        prefix.append(prefix[-1] & true[-l])
    forced = {}
    suffix = full
    for i in reversed(range(len(c))):
        l = c[i]
        hits = suffix & prefix[i] & ~(true[l] | true[-l])
        if hits:
            forced[l] = hits
        suffix &= true[-l]
    return suffix, forced


def proof_test(inside, edge, cs, c):
    """Cost on the local clauses. Try propagation, then one case split."""
    var = {v: i + 1 for i, v in enumerate(inside + edge)}

    def local(l):
        return var[l] if l > 0 else -var[-l]

    p = mc.Prop(len(var), [[local(l) for l in clause] for clause in cs])
    neg = [-local(l) for l in c]
    if p.refutes(neg):
        return 'direct'
    for v in var.values():
        if v not in neg and -v not in neg and p.refutes(neg + [v]) and p.refutes(neg + [-v]):
            return 'split'
    return 'more'


def resolve(inside, cs):
    """Resolve two ternary clauses with a shared visible literal.

    Both parents have just one private variable, the pivot. This test
    only needs occurrences, without computing a projection.
    """
    parents = {}
    out = set()
    for c in cs:
        if len(c) != 3:
            continue
        pivots = [l for l in c if abs(l) in inside]
        if len(pivots) != 1:
            continue
        p, = pivots
        a, b = (l for l in c if l != p)
        for common, other in ((a, b), (b, a)):
            for u in parents.get((-p, common), ()):
                if u != -other:
                    out.add(tuple(sorted({common, other, u}, key=abs)))
            parents.setdefault((p, common), []).append(other)
    return out


def totals(events, choices, full):
    """Combine firings, counting each literal once per assignment."""
    conflicts = 0
    forces = {}
    for bad, hits in events.values():
        conflicts |= bad
        for l, mask in hits.items():
            forces[l] = forces.get(l, 0) | mask
    opposed = 0
    for l, mask in forces.items():
        opposed |= mask & forces.get(-l, 0)
    valid = full & ~(conflicts | opposed)
    any_force = pairs = starts = 0
    for mask in forces.values():
        mask &= valid
        any_force |= mask
        pairs += mask.bit_count()
        starts += (mask & ~(mask << 1)).bit_count()

    def decisions(sign):
        return sum(bool(valid & (1 << i) & forces.get(sign * choice, 0))
                   for i, choice in enumerate(choices))

    return [conflicts.bit_count(), (opposed & ~conflicts).bit_count(),
            any_force.bit_count(), pairs, starts, decisions(1), decisions(-1),
            (conflicts & ~(conflicts << 1)).bit_count()]


def audit_units(n, cs, events, full):
    """Check each observed unit at the root, independently of earlier units."""
    units = [c[0] for c in events if len(c) == 1]
    if not units:
        return [0] * 4
    always = sum(events[l,][1].get(l) == full for l in units)
    binary = mc.Prop(n, (c for c in cs if len(c) == 2))
    cheap = [l for l in units if binary.refutes([-l])]
    del binary
    p = mc.Prop(n, cs)
    assert not p.root_conflict and not p.trail
    checked = [l for l in units if p.refutes([-l])]
    assert set(cheap) <= set(checked)
    total = len(p.trail) if p.assume(checked) else 'conflict'
    return [always, len(cheap), len(checked), total]


HEADER = ('formula input_clauses seed point first_conflict last_conflict decisions '
          'held blocks nontrivial width candidates fired direct split more '
          'conflict opposed force pairs starts agree disagree conflict_starts method '
          'always binary whole propagated').split()


def analyse(directory, stem, size, seed, point):
    n, cs = live_set.read_cnf(directory / f'{point}.cnf')
    true, choices, conflicts, full = read_trace(n, directory / f'{point}.trail')
    assert conflicts[0] >= point
    check_closed(cs, true, full)
    count = nontrivial = 0
    resolved = 0
    simple = {}
    candidates = [0] * 9
    events = {}
    checks = {}
    with (directory / f'{point}.hits').open('w') as f:
        for inside, edge, ids in mc.blocks(n, cs, 8):
            count += 1
            part = [cs[i] for i in ids]
            for c in resolve(inside, part):
                resolved += 1
                bad, hits = firing(c, true, full)
                if bad or hits:
                    assert proof_test(inside, edge, part, c) == 'direct'
                    simple[c] = bad, hits
            t = mc.project(inside, edge, part)
            primes = mc.primes(len(edge), t)
            nontrivial += bool(primes)
            for local, forbidden in primes:
                assert not (t & forbidden)
                c = mc.lift(local, edge)
                candidates[len(c)] += 1
                bad, hits = firing(c, true, full)
                if not (bad or hits) or c in events:
                    continue
                events[c] = bad, hits
                checks[c] = proof_test(inside, edge, part, c)
                print(c, checks[c], bad.bit_count(), {l: b.bit_count() for l, b in hits.items()},
                      inside, edge, ids, file=f)
    base = [stem, size, seed, point, conflicts[0], conflicts[-1], len(choices), len(cs), count, nontrivial]
    for width in (1, 2, 3, 4, 8):
        use = {c: value for c, value in events.items() if len(c) <= width}
        check = [sum(checks[c] == kind for c in use) for kind in ('direct', 'split', 'more')]
        audit = audit_units(n, cs, use, full) if width == 1 else ['-'] * 4
        yield (base + [width, sum(candidates[:width+1]), len(use)] + check
               + totals(use, choices, full) + ['prime'] + audit)
    yield (base + [3, resolved, len(simple), len(simple), 0, 0]
           + totals(simple, choices, full) + ['resolve'] + ['-'] * 4)


def selftest():
    # h = x XOR y, k = h XOR y, z = k, w = h XOR x. The projection
    # forces z when x is true. The same assignment with z false fails.
    inside, edge = [3, 4], [1, 2, 5, 6]
    cs = mc.toy()
    relation = mc.project(inside, edge, cs)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'toy.trail'
        # Signed toggles give [x], [x,-z,-k], [x], [-x], [].
        path.write_text('0 0 1 1 -5\n0 1 2 -5 -4 2\n1 2 1 -5 -4 5\n'
                        '1 3 1 1 -1 5\n2 4 0 -1 1\n')
        true, choices, _, full = read_trace(6, path)
    check_closed(cs, true, full)
    events = {mc.lift(c, edge): firing(mc.lift(c, edge), true, full)
              for c, _ in mc.primes(4, relation)}
    assert events[-1, 5] == (2, {5: 5})
    assert totals(events, choices, full) == [1, 0, 3, 3, 3, 1, 2, 1]
    assert proof_test(inside, edge, cs, (-1, 5)) == 'split'
    # The split multiplier example. Shared z, private pivot h.
    parents = [(-3, 1, 2), (3, -4, 2)]
    assert resolve([3], parents) == {(1, 2, -4)}
    assert proof_test([3], [1, 2, 4], parents, (1, 2, -4)) == 'direct'
    assert not resolve([3], [(-3, 1, 2), (3, -1, 2)])
    assert not resolve([3, 4], parents)
    # Two reasons for one literal count once. Contrary reasons conflict.
    assert totals({1: (0, {2: 3}), 2: (0, {2: 3}), 3: (0, {-2: 2})},
                  [2, 2], 3) == [0, 1, 1, 1, 1, 1, 0, 0]
    assert audit_units(3, [(1, 2), (-1, 2), (-2, 3)],
                       {(2,): (0, {2: 3})}, 3) == [1, 1, 1, 2]
    print('module_trail selftest passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    for name in ('build', 'selftest'):
        sub.add_parser(name)
    for name in ('record', 'analyse'):
        p = sub.add_parser(name)
        p.add_argument('seed', type=int)
        p.add_argument('prefixes', nargs='*', help='select from ' + ', '.join(PREFIXES))
    args = parser.parse_args()
    if args.command == 'build':
        build()
        return
    if args.command == 'selftest':
        selftest()
        return
    if set(args.prefixes) - set(PREFIXES):
        parser.error('unrecognized training formula prefix')
    writer = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    if args.command == 'analyse':
        writer.writerow(HEADER)
    for prefix, stem, size in inputs():
        if args.prefixes and prefix not in args.prefixes:
            continue
        directory = LOG / f'{prefix}-{args.seed}'
        if args.command == 'record':
            run_pair(directory, stem, args.seed)
        else:
            for point in POINTS:
                writer.writerows(analyse(directory, stem, size, args.seed, point))
                sys.stdout.flush()


if __name__ == '__main__':
    main()
