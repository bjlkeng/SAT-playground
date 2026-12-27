"""Compare DIMACS answers against direct Go search, including fixed setups."""
import itertools
import random
import subprocess
import sys
import tempfile
from pathlib import Path

from check import Board
from encode import Game
from direct import cached_board, search
from suite import HERE, OPTIONS, build, read_rows, selection

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cnf_prop import Prop, satisfiable


def solve_cnf(path, nv, nc, query):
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


def compare(path, rows, k, depth, openings=False, **options):
    board = Board(rows)
    game = Game(rows, **options)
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
                actual = (solve_cnf(path, nv, nc, query) if depth >= 3 else
                          satisfiable(solver, query) is not None)
                expected = wins if first is None else board.wins(pos, depth, first=first)
                assert actual == expected, (rows, k, depth, extra, first, actual, expected)
                tests += 1
    _, found = search(board, k, depth)
    assert (found is not None) == any(counts)
    if found is not None:
        assert len(found) == next(i for i, num in enumerate(counts) if num)
        assert board.valid(board.setup(found)) and board.wins(board.setup(found), depth)
    return tests, counts


def suite(**options):
    rng = random.Random(123)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'test.cnf'
        rows = ['.....', '.?X?.', '?.@.?', '.?X?.', '.....']
        total, counts = compare(path, rows, 2, 2, True, **options)
        assert counts == [0, 0, 6]
        for d in (1, 2, 3):
            for _ in range(20):
                cells = list(''.join(rng.choices('XO.', k=9)))
                for i, x in zip(rng.sample(range(9), 4), '@???'):
                    cells[i] = x
                rows = [''.join(cells[j:j+3]) for j in (0, 3, 6)]
                total += compare(path, rows, rng.randrange(4), d, **options)[0]
        # After Black B2, extending at A1 fails but White C2 captures C1.
        # In the second position Black C1 captures B1, and White cannot
        # immediately retake at B1 because it would restore the board.
        for rows, first, win in [(['...', '...', '.@X'], 4, False),
                                 (['...', '.X@', 'XO.'], 8, True)]:
            board = Board(rows)
            assert board.wins(board.setup([]), 2, first=first) == win
            total += compare(path, rows, 0, 2, True, **options)[0]
        print(options, total, 'CNF answers agree with exhaustive play')


def test_search():
    for compact, fixed, bound in itertools.product((False, True), repeat=3):
        suite(compact=compact, fixed_chain=fixed, liberty_bound=bound)
    for compact, bound in itertools.product((False, True), repeat=2):
        suite(compact=compact, track_chain=True, liberty_bound=bound)
    suite(reachable=True)
    suite(compact=True, track_chain=True, reachable=True)


def check_pairs(board, k, *, reuse=False):
    # With K+3 liberties, all K setup stones and Black's first move
    # must fill liberties or White can pass. Only two remain. No capture
    # was possible, so White's first move cannot violate simple ko.
    stones, libs = board.group(board.setup([]), board.target)
    assert 'X' not in board.diagram
    assert len(stones) == sum(c in 'O@' for c in board.diagram)
    assert len(libs) == k + 3 and all(board.diagram[i] == '?' for i in libs)
    extensions = passes = other = 0
    outside = [i for i, x in enumerate(board.setup([])) if x == '.' and i not in libs]
    previous = []
    for pair in itertools.combinations(sorted(libs), 2):
        b = board.setup(libs - set(pair))
        assert board.valid(b)
        # A move away from the two liberties often works for many pairs.
        # Only the order changes. Check the move again on the new position.
        for j in [*previous, *pair, None, *outside]:
            w = b if j is None else board.play(b, None, 'O', j)
            if w is None or board.wins(w, 2, b):
                continue
            if j in pair:
                extensions += 1
            elif j is None:
                passes += 1
            else:
                other += 1
                if reuse and j in outside:
                    outside.remove(j)
                    previous.append(j)
            break
        else:
            raise AssertionError((pair, 'no White defense'))
    return extensions, passes, other


def test_comb_defenses():
    cases = [(5, 8), (7, 22), (8, 28)]
    if '--comb19' in sys.argv:  # The 8,001 pairs take several minutes.
        cases.append((19, 124))
    for n, k in cases:
        path = HERE / 'boards' / f'comb{n}.txt'
        board = cached_board(path.read_text().splitlines())
        extensions, passes, other = check_pairs(board, k)
        print(f'{n}x{n} defenses by first success in order',
              f'extensions={extensions} passes={passes} elsewhere={other}')


def check_hard_positions():
    timings = {r['file']: r for r in read_rows('hard-times.tsv')}
    for row in selection('hard'):
        path = HERE / 'boards' / (row['board'] + '.txt')
        board = cached_board(path.read_text().splitlines())
        k, depth = int(row['budget']), int(row['moves'])
        result = timings[row['file']]
        if result['setup'] == '-':
            assert result['result'] == 'timeout' and depth == 3
            pairs = sum(check_pairs(board, k, reuse=True))
            print(row['file'], 'White defends all', pairs, 'pairs')
        else:
            assert result['result'] == 'SAT'
            stones = list(map(int, result['setup'].split(',')))
            first = int(result['opening'])
            assert len(set(stones)) == len(stones) <= k
            assert all(0 <= i < len(board.diagram) for i in [*stones, first])
            pos = board.setup(stones)
            assert board.valid(pos) and board.wins(pos, depth, first=first)
            print(row['file'], 'Black wins against every defense')


def test_deeper():
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'test.cnf'
        queries = 0
        for rows, depth in [(['?O.', '.@.', 'X.?'], 4),
                            (['.O?', 'X@O', '?..'], 5)]:
            queries += compare(path, rows, 1, depth, compact=True, fixed_chain=True)[0]
        print(queries, 'four- and five-move queries agree with direct play')

    # The longer deadline buys one fewer setup stone at each step.
    rows = (Path(__file__).with_name('boards')/'hook4.txt').read_text().splitlines()
    for d in (3, 4, 5):
        _, stones = search(Board(rows), 5, d)
        assert stones is not None and len(stones) == 8-d


def test_extensions():
    # A White stone that does not yet connect to the target can still die.
    # Check both a disconnected stone and the effect of filling the gap.
    rows = ['@.O', '...', '.??']
    game = Game(rows, track_chain=True)
    w = game.initial[1].copy()
    assert game.known_chain(w) == {0}
    w[1] = w[0]
    assert game.known_chain(w) == {0, 1, 2}

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'test.cnf'
        queries = 0
        for d in (3, 4):
            queries += compare(path, rows, 1, d, compact=True, track_chain=True)[0]
        # The same position loses at six and wins at seven.
        for d in (6, 7):
            n, wins = compare(path, ['@O.', 'OO.', 'O..'], 0, d,
                              compact=True, track_chain=True)
            assert wins == [d-6]
            queries += n
        queries += compare(path, ['@?', 'O.'], 1, 8, compact=True, track_chain=True)[0]
        print(queries, 'queries with tracked extensions agree with direct play')


def test_deadlines():
    # For each budget the first winning Black move count is exactly d.
    for name, k, d in [('ledge4', 1, 6), ('reply4', 1, 7),
                       ('block3', 2, 8), ('bay4', 3, 8)]:
        rows = (Path(__file__).with_name('boards') / (name + '.txt')).read_text().splitlines()
        board = cached_board(rows)
        assert search(board, k, d-1)[1] is None
        assert search(board, k, d)[1] is not None
        if d == 8:
            assert search(board, k-1, d)[1] is None

    # One extra setup stone saves a move in the six-point eye on step6.
    # The same change saves five moves on pool7.
    for name, deadlines in [('bend5', {0: 11, 1: 10, 2: 9}),
                            ('step6', {1: 15, 2: 14, 3: 13, 4: 12}),
                            ('pool7', {1: 14, 2: 9}), ('trail7', {1: 11}),
                            ('knee6', {4: 12})]:
        rows = (Path(__file__).with_name('boards') / (name + '.txt')).read_text().splitlines()
        board = cached_board(rows)
        for k, d in deadlines.items():
            assert search(board, k, d-1)[1] is None
            assert search(board, k, d)[1] is not None


def test_histories():
    # White C3 can capture all five black stones after Black B1.
    # A1 then becomes a legal Black move even though it was fixed at setup.
    rows = ['@OOO', 'O??O', '??OO', 'X?OO']
    game = Game(rows, compact=True, track_chain=True, reachable=True)
    assert len(game.points) == 7
    history = game.histories
    pos = history.board.setup([5, 8, 9])
    first = history.advance([(pos, None)])
    assert set(first) == {None, 6, 13}
    assert any(p[12] == '.' and ko[12] == 'X' for p, ko in first[6])
    assert any(b[12] == 'X' for b, _ in history.advance(first[6])[None])

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'test.cnf'
        total = 0
        for rows, d in [(['?O.', '.@.', 'X.?'], 4), (['.O?', 'X@O', '?..'], 5),
                        (['O@?', 'O.O', 'OO?'], 4), (['@O.', 'OO.', 'O.?'], 7)]:
            total += compare(path, rows, 1, d, openings=True, compact=True,
                             track_chain=True, reachable=True)[0]
        print(total, 'queries with reachable histories agree with direct play')


def test_core():
    from check_core import extract

    # The first, third and fourth clauses contradict each other. Variable
    # 3 is renumbered once, even though it occurs in two separate ranges.
    header = b'c example\np cnf 3 4\n'
    first, skip, last = b'3 1 0\n', b'2 0\n', b'-3 0\n-1 0\n'
    formula = header + first + skip + last
    a, b, c, d = (len(header), len(header + first),
                  len(header + first + skip), len(formula))
    with tempfile.TemporaryDirectory() as tmp:
        source, spans, core = (Path(tmp) / f for f in ('test.cnf', 'ranges', 'core.cnf'))
        source.write_bytes(formula)
        spans.write_text(f'{a} {b}\n{c} {d}\n')
        assert extract(source, spans, core) == 3
        assert core.read_text().split() == 'p cnf 2 3 1 2 0 -1 0 -2 0'.split()
        # Dropping a literal, even just the minus sign, can create a false proof.
        for invalid in ('', f'0 {b}', f'{c+1} {d}', f'{a} {b-1}',
                        f'{a} {d+1}', f'{a} {b}\n{a} {b}'):
            spans.write_text(invalid)
            try:
                extract(source, spans, core)
            except ValueError:
                continue
            raise AssertionError(('accepted invalid ranges', invalid))


def test_competition():
    rows = selection('competition')
    unsat = selection('unsat')
    assert len(rows) == len({r['file'] for r in rows}) == 20
    assert len(unsat) == 10 and all(r['answer'] == 'UNSAT' for r in unsat)
    for row in unsat:
        assert (HERE / 'cores' / Path(row['file']).with_suffix('.ranges')).is_file()
    sat = [r for r in rows if r['answer'] == 'SAT']
    assert len(sat) == 10
    earlier = {r['file']: r for group in ('suite', 'wide', 'hard')
               for r in selection(group)}
    shortlist = (HERE / 'shortlist.md').read_text()
    for row in sat:
        assert row['file'] in earlier and row['file'] in shortlist
    for row in rows:
        if row['file'] in earlier:
            assert row == dict(earlier[row['file']], answer=row['answer'])

    times = read_rows('competition-times.tsv')
    assert [r['file'] for r in times] == [r['file'] for r in rows]
    assert sum(t['result'] != 'timeout' and float(t['elapsed_s']) <= 3600
               for t in times) == 17
    for row, t in zip(rows, times):
        assert float(t['minisat_cutoff_s']) > 60
        if row['answer'] == 'SAT':
            assert t['result'] == 'SAT' and float(t['elapsed_s']) <= 3600
        else:
            assert t['result'] in ('UNSAT', 'timeout')
            assert 0 < float(t['first_conflict_report_cpu_s']) < float(t['cpu_s']) - 1800
            assert float(t['elapsed_s']) > 1800
            assert float(t['minisat_elapsed_s']) >= float(t['minisat_cutoff_s'])
            assert float(t['minisat_cpu_s']) > 60
            assert 0 < int(t['core_clauses']) <= int(row['clauses'])
            assert int(t['proof_bytes']) > 0
            if t['result'] == 'timeout':
                assert float(t['elapsed_s']) >= int(t['limit_s']) == 5000


def test_suite():
    rows = selection('suite')
    assert len(rows) == 20
    wide = selection('wide')
    hard = selection('hard')
    assert len(wide) == 4 and len(hard) == 10
    assert all(r['encoding'] == 'tracked' for r in wide + hard)
    timings = read_rows('hard-times.tsv')
    assert len(timings) == len(hard)
    assert {r['file'] for r in timings} == {r['file'] for r in hard}
    for r in timings:
        assert r['result'] in ('SAT', 'timeout')
        assert 1800 < float(r['elapsed_s'])
        if r['result'] == 'timeout':
            assert float(r['elapsed_s']) >= int(r['limit_s']) == 5000
    wanted = {r['file'] for r in timings + read_rows('wide-times.tsv')
              if r['result'] == 'timeout'}
    assert len(wanted) == 5
    assert {r['file'] for r in selection('timeouts')} == wanted
    rows.extend(wide + hard)
    known = {r['file'] for r in rows}
    rows.extend(r for r in selection('unsat') if r['file'] not in known)
    for key in ('file', 'sha256'):
        assert len({r[key] for r in rows}) == len(rows)
    for row in rows:
        diagram = (HERE / 'boards' / (row['board'] + '.txt')).read_text()
        Board(diagram.splitlines())
        assert row['encoding'] in OPTIONS
        assert 0 <= int(row['budget']) <= diagram.count('?')

    # The original generator interleaved adjacency and liberty tests.
    # A change in their order preserves counts but changes this digest.
    toy = dict(file='tiny.cnf', board='block3', encoding='full',
               moves=3, budget=1, variables=10248, clauses=33278,
               sha256='e88e511b93a96b809535b3dd7291581d9394105f43479a4a13dbe83731158b49')
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        build(directory, toy, False)
        build(directory, toy, True)
        path = directory / toy['file']
        path.write_bytes(b'changed')
        try:
            build(directory, toy, False)
        except ValueError:
            assert path.read_bytes() == b'changed'
        else:
            raise AssertionError('accepted a changed benchmark')


if __name__ == '__main__':
    test_search()
    test_comb_defenses()
    test_deeper()
    test_extensions()
    test_deadlines()
    test_histories()
    test_suite()
    test_competition()
    test_core()
    if '--hard' in sys.argv:
        check_hard_positions()
