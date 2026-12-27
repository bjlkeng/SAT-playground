#!/usr/bin/env python3
"""Verify Go refutations on subsets of the generated clauses."""
import argparse
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from .suite import HERE, selection, verify
else:
    from suite import HERE, selection, verify

sys.path.insert(0, str(HERE.parent))
from proof_gate import find_drat_trim, run_drat


def extract(source, ranges, target):
    """Copy whole clauses from sorted, disjoint byte ranges of a known CNF."""
    names = {}
    count = 0
    with source.open('rb') as src, target.open('w') as dst:
        header = src.readline()
        while header.startswith(b'c '):
            header = src.readline()
        kind, fmt, n, m = header.split()
        if (kind, fmt) != (b'p', b'cnf'):
            raise ValueError('missing DIMACS header')
        variables = int(n)
        last = src.tell()
        # Reserve room for the header. Renumber once across all ranges.
        dst.write(' ' * 60 + '\n')
        for line in ranges.read_text().splitlines():
            start, end = map(int, line.split())
            if not last <= start < end:
                raise ValueError('expected ordered clause ranges after the header')
            src.seek(start - 1)
            if src.read(1) != b'\n':
                raise ValueError('range starts within a clause')
            pos = start
            while pos < end:
                raw = src.readline()
                pos += len(raw)
                if not raw.endswith(b'\n') or pos > end:
                    raise ValueError('range ends within a clause or beyond the file')
                fields = raw.split()
                if not fields or fields.pop() != b'0':
                    raise ValueError('missing clause terminator')
                result = []
                for x in map(int, fields):
                    v = abs(x)
                    if not 0 < v <= variables:
                        raise ValueError('literal out of range')
                    i = names.setdefault(v, len(names) + 1)
                    result.append(str(i if x > 0 else -i))
                result.append('0')
                dst.write(' '.join(result) + '\n')
                count += 1
            last = end
        if not 0 < count <= int(m):
            raise ValueError('invalid clause count')
        dst.seek(0)
        dst.write(f'p cnf {len(names)} {count}')
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnfs', type=Path)
    method = parser.add_mutually_exclusive_group(required=True)
    method.add_argument('--proofs', type=Path, help='directory of existing DRAT proofs')
    method.add_argument('--solver', type=Path, help='solver 13 binary to produce new proofs')
    parser.add_argument('--only', metavar='FILE')
    parser.add_argument('--timeout', type=int, default=1800,
                        help='checker time limit in seconds per proof')
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error('timeout must be positive')
    rows = selection('unsat')
    if args.only is not None:
        rows = [r for r in rows if r['file'] == args.only]
        if not rows:
            parser.error('unknown filename ' + args.only)
    checker = find_drat_trim()
    if not checker:
        parser.error('drat-trim is required')
    for row in rows:
        source = args.cnfs / row['file']
        verify(source, row)
        ranges = HERE / 'cores' / (source.stem + '.ranges')
        with TemporaryDirectory() as temp:
            core = Path(temp) / 'core.cnf'
            count = extract(source, ranges, core)
            if args.solver:
                proof = Path(temp) / 'core.drat'
                result = subprocess.run([args.solver.resolve(), '--structclauses=0', core, proof],
                                        stdout=subprocess.DEVNULL, timeout=args.timeout)
                if result.returncode != 20:
                    sys.exit(f'{source.name} solver returned {result.returncode}')
            else:
                proof = args.proofs / (source.stem + '.drat')
            if not proof.is_file():
                sys.exit(f'missing proof {proof}')
            verdict = run_drat(checker, core, proof, args.timeout)
            if verdict != 'ok':
                sys.exit(f'{source.name} {verdict}')
            print(source.name, 'UNSAT verified on', count, 'clauses', flush=True)


if __name__ == '__main__':
    main()
