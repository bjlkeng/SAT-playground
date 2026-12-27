#!/usr/bin/env python3
"""Generate the Go benchmarks one at a time and check their DIMACS hashes."""
import argparse
import csv
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from .encode import F, T, Game
else:
    from encode import F, T, Game

HERE = Path(__file__).resolve().parent
OPTIONS = {
    'full': {},
    'fixed': dict(compact=True, fixed_chain=True),
    'tracked': dict(compact=True, track_chain=True),
    'reachable': dict(compact=True, track_chain=True, reachable=True),
}


class Benchmark(Game):
    def finish(self, b, w):
        if self.compact:
            return super().finish(b, w)
        # Preserve the variable numbers of the original full expansion.
        # It built each adjacency test immediately before its liberty test.
        seeds = [F] * len(w)
        seeds[self.target] = T
        group = self.reach(w, seeds)
        liberties = [self.both(-b[i], -w[i], self.any(*(group[j] for j in nb)))
                     for i, nb in enumerate(self.adj)]
        return self.at_most(liberties, 1)

    def write(self, path, names, comments):
        # Gate construction is complete. Release its lookup table before
        # allocating the index used to number the variables in DIMACS.
        self.memo.clear()
        return super().write(path, names, comments)


def verify(path, row):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    if digest.hexdigest() != row['sha256']:
        raise ValueError(f'{path} differs from the benchmark manifest')


def build(directory, row, check_only):
    path = directory / row['file']
    if path.exists() or check_only:
        verify(path, row)
        return
    rows = (HERE / 'boards' / (row['board'] + '.txt')).read_text().splitlines()
    with TemporaryDirectory(dir=directory) as tmp:
        candidate = Path(tmp) / path.name
        counts = Benchmark(rows, **OPTIONS[row['encoding']]).generate(
            candidate, int(row['budget']), int(row['moves']))
        if counts != (int(row['variables']), int(row['clauses'])):
            raise ValueError(f'{path} has unexpected variable or clause counts')
        verify(candidate, row)
        path.hardlink_to(candidate)


def read_rows(filename):
    with (HERE / filename).open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def selection(name):
    if name == 'unsat':
        return [r for r in read_rows('competition.tsv') if r['answer'] == 'UNSAT']
    if name != 'timeouts':
        return read_rows(name + '.tsv')
    # The wider timings also contain six completed runs from the first set.
    rows = []
    for group in ('wide', 'hard'):
        timed_out = {r['file'] for r in read_rows(group + '-times.tsv')
                     if r['result'] == 'timeout'}
        rows.extend(r for r in read_rows(group + '.tsv') if r['file'] in timed_out)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--check-only', action='store_true',
                        help='verify existing plain CNFs without generating missing files')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--wide', dest='group', action='store_const', const='wide',
                       help='use the separate larger boards in wide.tsv')
    group.add_argument('--hard', dest='group', action='store_const', const='hard',
                       help='use the ten additional hard cases in hard.tsv')
    group.add_argument('--timeouts', dest='group', action='store_const', const='timeouts',
                       help='select solver 13 timeouts from the wide and hard sets')
    group.add_argument('--competition', dest='group', action='store_const', const='competition',
                       help='use the balanced 20 in competition.tsv')
    group.add_argument('--unsat', dest='group', action='store_const', const='unsat',
                       help='use the ten proved UNSAT cases from the competition selection')
    parser.set_defaults(group='suite')
    parser.add_argument('--only', metavar='FILE', action='append',
                        help='select a filename from the manifest, repeatable')
    args = parser.parse_args()
    rows = selection(args.group)
    if args.only:
        unknown = set(args.only) - {r['file'] for r in rows}
        if unknown:
            parser.error('unknown filenames ' + ', '.join(sorted(unknown)))
        rows = [r for r in rows if r['file'] in args.only]
    if not args.check_only:
        args.directory.mkdir(parents=True, exist_ok=True)
    for row in rows:
        print(row['file'], flush=True)
        build(args.directory, row, args.check_only)
    print(f'Verified {len(rows)}' + (' CNF' if len(rows) == 1 else ' CNFs'))


if __name__ == '__main__':
    main()
