"""Check the complete submission ZIP without unpacking the 20 large CNFs."""
import argparse
import csv
import hashlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
OUTPUT = HERE.parents[2] / 'output'


def verify(archive, paper, jobs):
    with (HERE.parent / 'competition.tsv').open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    expected = {'instances/' + r['file']: r for r in rows}
    if (len(rows) != 20 or len(expected) != 20 or len({r['sha256'] for r in rows}) != 20
            or sorted(r['answer'] for r in rows) != ['SAT'] * 10 + ['UNSAT'] * 10):
        raise ValueError('expected 20 distinct CNFs with 10 SAT and 10 UNSAT answers')

    with ZipFile(archive) as z:
        if sorted(z.namelist()) != sorted([*expected, 'go-tsumego.pdf']):
            raise ValueError('unexpected, missing or repeated ZIP members')
        if z.read('go-tsumego.pdf') != paper.read_bytes():
            raise ValueError('the archived paper differs from the standalone PDF')

        def check(name):
            row = expected[name]
            if z.getinfo(name).file_size != int(row['bytes']):
                raise ValueError(f'{name} has the wrong size')
            with z.open(name) as f:
                digest = hashlib.file_digest(f, 'sha256').hexdigest()
            if digest != row['sha256']:
                raise ValueError(f'{name} differs from the manifest')
            print('Verified', name, flush=True)

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for _ in pool.map(check, sorted(expected, key=lambda f: -z.getinfo(f).file_size)):
                pass
    print('Verified 20 CNFs and the benchmark paper')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, nargs='?', default=OUTPUT / 'go-tsumego-submission.zip')
    parser.add_argument('--paper', type=Path, default=OUTPUT / 'pdf/go-tsumego.pdf')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    verify(args.archive, args.paper, args.jobs)
