"""Check a decoded setup and opening by playing Go on strings, without CNF gates."""
import argparse
from pathlib import Path


class Board:
    def __init__(self, rows):
        n = len(rows)
        self.diagram = ''.join(rows)
        if (n < 2 or any(len(row) != n for row in rows) or self.diagram.count('@') != 1
                or set(self.diagram) - set('XO@.?')):
            raise ValueError('expected a square board using XO.?, with one @ target')
        self.target = self.diagram.index('@')
        self.neighbors = []
        for i in range(n*n):
            y, x = divmod(i, n)
            self.neighbors.append([r*n+c for r, c in
                                   ((y-1, x), (y+1, x), (y, x-1), (y, x+1))
                                   if 0 <= r < n and 0 <= c < n])

    def setup(self, extra):
        if any(self.diagram[i] != '?' for i in extra):
            raise ValueError('setup outside candidate points')
        return ''.join('X' if i in extra else s for i, s in
                       enumerate(self.diagram.replace('@', 'O').replace('?', '.')))

    def group(self, pos, i):
        seen, liberties, stack = {i}, set(), [i]
        while stack:
            for j in self.neighbors[stack.pop()]:
                if pos[j] == '.':
                    liberties.add(j)
                elif pos[j] == pos[i] and j not in seen:
                    seen.add(j)
                    stack.append(j)
        return seen, liberties

    def valid(self, pos):
        return all(self.group(pos, i)[1] for i, s in enumerate(pos) if s != '.')

    def play(self, pos, ko, color, i):
        if pos[i] != '.':
            return None
        p = list(pos)
        p[i] = color
        for j in self.neighbors[i]:
            if p[j] not in (color, '.'):
                stones, libs = self.group(p, j)
                if not libs:
                    for x in stones:
                        p[x] = '.'
        after = ''.join(p)
        if after == ko or not self.group(after, i)[1]:
            return None
        return after

    def wins(self, pos, depth, ko=None, first=None):
        # Even if White always passes, each Black move fills at most one
        # current liberty. Try the liberties first.
        _, libs = self.group(pos, self.target)
        if len(libs) > depth:
            return False
        # With no move to spare, playing elsewhere loses to passes.
        options = sorted(libs)
        if len(libs) < depth:
            options.extend(i for i, s in enumerate(pos) if s == '.' and i not in libs)
        for i in options if first is None else [first]:
            b = self.play(pos, ko, 'X', i)
            if b is None:
                continue
            if b[self.target] != 'O':
                return True
            if depth == 1:
                continue
            # Try White extensions first, then a pass and all other replies.
            replies = sorted(libs - {i}) + [None]
            replies.extend(j for j, s in enumerate(b) if s == '.' and j not in libs)
            for j in replies:
                w = b if j is None else self.play(b, pos, 'O', j)
                if w is not None and not self.wins(w, depth-1, b):
                    break
            else:
                return True
        return False


def verify(cnf, output):
    model = set()
    with open(output) as stream:
        for line in stream:
            if line.startswith('v '):
                for x in map(int, line.split()[1:]):
                    if x and -x in model:
                        raise ValueError('inconsistent model')
                    model.add(x)
    extra, first = [], []
    with open(cnf) as stream:
        _, _, k, depth = next(stream).split()
        rows = [next(stream).split()[1]]
        rows.extend(next(stream).split()[1] for _ in range(len(rows[0])-1))
        for line in stream:
            if line.startswith('p '):
                break
            _, which, point, v = line.split()
            if int(v) in model:
                (extra if which == 'setup' else first).append(int(point))
        for number, line in enumerate(stream, 1):
            if not any(int(x) in model for x in line.split()[:-1]):
                raise ValueError(f'unsatisfied clause {number}')
    board = Board(rows)
    pos = board.setup(extra)
    if len(extra) > int(k) or len(first) != int(int(depth) > 1) or not board.valid(pos):
        raise ValueError('invalid setup or opening')
    if not board.wins(pos, int(depth), first=first[0] if first else None):
        raise ValueError('White can escape')
    return extra, first


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnf', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    print('verified', *verify(args.cnf, args.output))
