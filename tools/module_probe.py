#!/usr/bin/env python3
"""Follow-up on the three smallest formulas with blocks in module_census.py.

Run 'selftest' to check the example, 'held' to repeat the census at
1,000 conflicts, 'refine' to measure
how many blocks reject each outer model, or 'audit' to leave absent bits
open when checking those rejections. Each round starts a fresh solver.
This is a diagnostic, never a proof of the original formula.
"""
import csv
import subprocess
import sys
import tempfile
from pathlib import Path

import live_set
import module_census as mc
from proof_gate import check_unsat


def run(path, proof, seed, limit):
    cmd = [live_set.DEFAULT_SOLVER, f'--seed={seed}', f'--conflicts={limit}',
           '--no-binary', path, proof]
    r = subprocess.run(cmd, capture_output=True, text=True, env=live_set.child_env(),
                       timeout=60)
    stats = live_set.read_solver_output(r.stdout)
    if r.returncode != live_set.EXIT_OF.get(stats.get('answer')):
        raise RuntimeError((cmd, r.returncode, r.stderr, r.stdout[-500:]))
    if r.returncode == 0 and stats.get('conflicts', -1) < limit:
        raise RuntimeError('premature UNKNOWN')
    if r.returncode == 20 and check_unsat(path, proof, 60) != 'ok':
        raise RuntimeError('unverified outer refutation')
    model = {int(l) for line in r.stdout.splitlines() if line.startswith('v ')
             for l in line.split()[1:] if int(l)}
    return stats, model


def held(stem, path):
    with tempfile.TemporaryDirectory() as tmp:
        proof, out = Path(tmp) / 'proof', Path(tmp) / 'held.cnf'
        r, _ = run(path, proof, 0, 1000)
        assert r['answer'] == 'UNKNOWN' and 'split' not in r
        h = live_set.analyse(path, proof, str(proof) + '.derived.cnf', r['stage_clauses'], out=out)
        diff = [h['raw_two'] - r['solver_two'],
                h['raw_longer'] - r['solver_longer'] - r['solver_learned']]
        n, cs, p = mc.residual(out)
        return mc.measure(stem, n, cs, p, 8) + [r['conflicts'], h['unmatched_deletes']] + diff


def write_cnf(path, n, clauses):
    with open(path, 'w') as f:
        print('p cnf', n, len(clauses), file=f)
        for c in clauses:
            print(*c, 0, file=f)


def check(clauses, model):
    assert not any(-l in model for l in model)
    assert all(any(l in model for l in c) for c in clauses)


def failures(parts, model):
    for j, (_, edge, _, t) in enumerate(parts):
        row = sum(1 << i for i, v in enumerate(edge) if v in model)
        if not (t >> row) & 1:
            choices = (c for c, b in mc.primes(len(edge), t) if (b >> row) & 1)
            yield j, mc.lift(min(choices, key=len), edge)


def extend(parts, model, cs, fixed, original):
    for inside, edge, ids, _ in parts:
        row = sum(1 << i for i, v in enumerate(edge) if v in model)
        full = mc.table(edge + inside, [cs[i] for i in ids])
        value = next(x for x in range(1 << len(inside))
                     if (full >> (row | (x << len(edge)))) & 1)
        for i, v in enumerate(inside):
            model.discard(v)
            model.discard(-v)
            model.add(v if value & (1 << i) else -v)
    for l in fixed:
        model.discard(-l)
        model.add(l)
    check(original, model)


def audit(active, parts, model, bad, p):
    """Separate failures forced by the outer assignment from arbitrary completions."""
    visible = {abs(l) for c in active for l in c}
    exposed = {v for _, edge, _, _ in parts for v in edge}
    missing = exposed - visible
    fixed = [l for l in model if abs(l) in visible]
    definite = 0
    for j, _ in bad:
        _, edge, _, t = parts[j]
        full, pos = mc.masks(len(edge))
        for v, mask in zip(edge, pos):
            if v in visible:
                t &= mask if v in model else full ^ mask
        definite += not t
    return [len(exposed), len(missing), len(bad), definite, int(p.refutes(fixed))]


def refine(stem, path, w, audit_only=False):
    n, cs, p = mc.residual(path)
    parts, removed, short, smaller = [], set(), set(), []
    for inside, edge, ids in mc.blocks(n, cs, 8):
        assert removed.isdisjoint(ids)
        removed.update(ids)
        t = mc.project(inside, edge, [cs[i] for i in ids])
        parts.append((inside, edge, ids, t))
        cover = [mc.lift(c, edge) for c in mc.summary(len(edge), t)[0]]
        smaller.extend(cover if len(cover) < len(ids) else [cs[i] for i in ids])
        short.update(mc.lift(c, edge) for c, _ in mc.primes(len(edge), t) if len(c) <= 2)
    outside = [c for i, c in enumerate(cs) if i not in removed]
    boundary = {v for _, edge, _, _ in parts for v in edge}
    methods = [('full', cs), ('smaller', outside + smaller), ('empty', outside),
               ('short', outside + sorted(short)), ('restore', outside)]
    for seed in ((0,) if audit_only else (0, 1)):
        for mode, start in methods:
            if audit_only and mode != 'empty':
                continue
            active = list(start)
            touched = set()
            for step in range(1, 6):
                with tempfile.TemporaryDirectory() as tmp:
                    cnf, proof = Path(tmp) / 'outer.cnf', Path(tmp) / 'proof'
                    write_cnf(cnf, n, active)
                    r, model = run(cnf, proof, seed, 2000)
                bad, cuts = [], set()
                status = r['answer']
                if status == 'SATISFIABLE':
                    check(active, model)
                    # Choose false for any visible bit the solver left open.
                    model.update(-v for v in boundary if v not in model)
                    bad = list(failures(parts, model))
                    if bad:
                        assert mode not in ('full', 'smaller')
                        status = 'spurious'
                        touched.update(j for j, _ in bad)
                        cuts = {c for _, c in bad}
                        assert all(not model.intersection(c) for c in cuts)
                    else:
                        extend(parts, model, cs, p.trail, live_set.read_cnf(path)[1])
                        status = 'checked_model'
                if audit_only:
                    if bad:
                        w.writerow([stem, step, r['work']] + audit(active, parts, model, bad, p))
                else:
                    w.writerow([stem, seed, mode, step, len(active), r['work'], r['conflicts'],
                                status, len(parts), len(bad), len(touched), len(cuts),
                                sum(map(len, cuts))])
                sys.stdout.flush()
                if not bad:
                    break
                if mode == 'restore':
                    active.extend(cs[i] for j, _ in bad for i in parts[j][2])
                else:
                    active.extend(sorted(cuts))


def selftest():
    cs, edge, inside = mc.toy(), [1, 2, 5, 6], [3, 4]
    parts = [(inside, edge, list(range(len(cs))), mc.project(inside, edge, cs))]
    for bits in range(16):
        model = {v if bits & (1 << i) else -v for i, v in enumerate(edge)}
        bad = list(failures(parts, model))
        if bits % 4 == bits // 4:
            assert not bad
            extend(parts, model, cs, [], cs)
        else:
            assert len(bad) == 1 and len(bad[0][1]) == 2
            assert not model.intersection(bad[0][1])
    # Require x != z. Split on y to prove each direction of x = z.
    with tempfile.TemporaryDirectory() as tmp:
        cnf, proof = Path(tmp) / 'toy.cnf', Path(tmp) / 'toy.drat'
        write_cnf(cnf, 6, cs + [(1, 5), (-1, -5)])
        proof.write_text('-1 5 2 0\n-1 5 -2 0\n-1 5 0\n'
                         '1 -5 2 0\n1 -5 -2 0\n1 -5 0\n1 0\n0\n')
        assert check_unsat(cnf, proof, 10) == 'ok'
    print('OK: 4 extensions, 12 rejected boundary assignments and a checked proof')


if __name__ == '__main__':
    if sys.argv[1:] == ['selftest']:
        selftest()
        sys.exit(0)
    w = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    if sys.argv[1:] == ['held']:
        w.writerow(['formula', 'width', 'residual'] + mc.FIELDS +
                   ['conflicts', 'unmatched_deletes', 'extra_binary', 'extra_long'])
    elif sys.argv[1:] == ['refine']:
        w.writerow('formula seed method round clauses work conflicts outcome blocks rejected '
                   'ever_rejected distinct_cuts cut_literals'.split())
    elif sys.argv[1:] == ['audit']:
        w.writerow('formula round work boundary absent rejected definite propagation_conflict'.split())
    else:
        sys.exit(__doc__)
    for stem in mc.sample():
        if stem.startswith(('9ea8deb', 'e207ba2', '3ec81fc')):
            path = mc.ROOT / 'sat-comp-2025' / (stem + '.cnf.xz')
            print(stem, file=sys.stderr)
            if sys.argv[1] == 'held':
                w.writerow(held(stem, path))
            else:
                refine(stem, path, w, sys.argv[1] == 'audit')
            sys.stdout.flush()
