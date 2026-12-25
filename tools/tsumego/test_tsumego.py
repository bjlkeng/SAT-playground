"""Compare DIMACS answers against direct Go search, including fixed setups."""
import itertools
import random
import subprocess
import sys
import tempfile
from pathlib import Path

from check import Board
from encode import Game

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cnf_prop import Prop, satisfiable


def three_moves(path, nv, nc, query):
    # Plain DPLL spends most of its time branching on inactive replies here.
    # Run the repo solver without the expensive structural preprocessing.
    binary = Path(__file__).resolve().parents[2]/'solver/13-kissat-rs/target/release/sat-solver'
    header = f'p cnf {nv} {nc}\n'
    text = path.read_text().replace(header, f'p cnf {nv} {nc+len(query)}\n')
    text += ''.join(f'{x} 0\n' for x in query)
    r = subprocess.run([binary, '-q', '--structclauses=0'], input=text, text=True,
                       stdout=subprocess.PIPE, timeout=20)
    assert r.returncode in (10, 20), r.stdout[-100:]
    return r.returncode == 10


def compare(path, rows, k, depth, openings=False):
    board = Board(rows)
    game = Game(rows)
    nv, nc = game.generate(path, k, depth)
    names, clauses = {}, []
    for line in path.read_text().splitlines():
        fields = line.split()
        if fields[0] == 'c':
            if fields[1] in ('setup', 'first'):
                names[fields[1], int(fields[2])] = int(fields[3])
        elif fields[0] == 'p':
            assert fields == ['p', 'cnf', str(nv), str(nc)]
        else:
            assert fields[-1] == '0'
            clauses.append(list(map(int, fields[:-1])))
    assert len(clauses) == nc
    assert {abs(x) for c in clauses for x in c} == set(range(1, nv+1))
    solver = Prop(nv, clauses)
    counts = [0] * (k+1)
    tests = 0
    for size in range(len(game.setup)+1):
        for extra in itertools.combinations(game.setup, size):
            pos = board.setup(extra)
            assume = [v if i in extra else -v for (kind, i), v in names.items()
                      if kind == 'setup']
            valid = size <= k and board.valid(pos)
            wins = valid and board.wins(pos, depth)
            counts[min(size, k)] += wins
            for first in [None] + (list(game.opening) if openings and valid else []):
                query = assume if first is None else assume + [names['first', first]]
                actual = (three_moves(path, nv, nc, query) if depth == 3 else
                          satisfiable(solver, query) is not None)
                expected = wins if first is None else board.wins(pos, depth, first=first)
                assert actual == expected, (rows, k, depth, extra, first, actual, expected)
                tests += 1
    return tests, counts


def test_search():
    rng = random.Random(123)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'test.cnf'
        rows = ['.....', '.?X?.', '?.@.?', '.?X?.', '.....']
        total, counts = compare(path, rows, 2, 2, True)
        assert counts == [0, 0, 6]
        for d in (1, 2, 3):
            for _ in range(20):
                cells = list(''.join(rng.choices('XO.', k=9)))
                for i, x in zip(rng.sample(range(9), 4), '@???'):
                    cells[i] = x
                rows = [''.join(cells[j:j+3]) for j in (0, 3, 6)]
                total += compare(path, rows, rng.randrange(4), d)[0]
        print(total, 'CNF answers agree with exhaustive play')


if __name__ == '__main__':
    test_search()
