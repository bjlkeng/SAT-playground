"""Enumerate legal setup choices and check each by playing Go."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from time import monotonic
import argparse

from check import Board


def cached_board(rows):
    """Reuse answers on this board, including the previous position for ko."""
    board = Board(rows)
    board.wins = lru_cache(maxsize=400_000)(board.wins)
    board.play = lru_cache(maxsize=400_000)(board.play)
    return board


def candidates(board, k, depth):
    # If White always passes, Black can fill at most depth liberties.
    # The setup must therefore fill at least len(libs) - depth of them.
    choices = {i for i, s in enumerate(board.diagram) if s == '?'}
    _, libs = board.group(board.setup([]), board.target)
    adjacent = sorted(choices & libs)
    other = sorted(choices - libs)
    need = max(0, len(libs) - depth)
    for size in range(need, k + 1):
        for n in range(min(size, len(adjacent)), need - 1, -1):
            for on in combinations(adjacent, n):
                for off in combinations(other, size - n):
                    yield on + off


def search(board, k, depth):
    """Return the number of legal setups tested and the first win, if any."""
    if depth < 1 or not 0 <= k <= board.diagram.count('?'):
        raise ValueError('invalid depth or setup budget')
    tested = 0
    for stones in candidates(board, k, depth):
        pos = board.setup(stones)
        if board.valid(pos):
            tested += 1
            if board.wins(pos, depth):
                return tested, stones
    return tested, None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('board', type=Path)
    parser.add_argument('k', type=int)
    parser.add_argument('depth', type=int)
    parser.add_argument('--cache', action='store_true',
                        help='reuse answers for repeated positions')
    args = parser.parse_args()
    rows = args.board.read_text().splitlines()
    board = cached_board(rows) if args.cache else Board(rows)
    start = monotonic()
    tested, stones = search(board, args.k, args.depth)
    print('UNSAT' if stones is None else 'SAT', tested, round(monotonic()-start, 5), stones)
