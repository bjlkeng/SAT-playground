#!/usr/bin/env python3
"""Construct a Go setup from which Black can force a capture in bounded play."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path

if __package__:
    from .check import Board
else:
    from check import Board

T, F = 1, -1


class Circuit:
    """AND gates with signed inputs. Only write gates used by the constraints."""

    def __init__(self):
        self.args = [None, None]
        self.memo = {}
        self.constraints = []

    def var(self):
        self.args.append(None)
        return len(self.args) - 1

    def both(self, *xs):
        if F in xs:
            return F
        s = set(xs)
        s.discard(T)
        if not s:
            return T
        if len(s) == 1:
            return s.pop()
        if any(-x in s for x in s):
            return F
        key = tuple(sorted(s))
        if key not in self.memo:
            self.memo[key] = len(self.args)
            self.args.append(key)
        return self.memo[key]

    def any(self, *xs):
        return -self.both(*(-x for x in xs))

    def at_most(self, xs, k):
        # row[j] means at least j inputs so far are true.
        if k < 0:
            return F
        row = [T] + [F] * (k + 1)
        for x in xs:
            if x != F:
                for j in range(k + 1, 0, -1):
                    row[j] = self.any(row[j], self.both(row[j - 1], x))
        return -row[-1]

    def write(self, path, names, comments):
        used = {abs(x) for x in self.constraints}
        gates = []
        for v in range(len(self.args) - 1, 1, -1):
            if v in used and self.args[v]:
                used.update(map(abs, self.args[v]))
                gates.append(v)
        used.discard(T)
        index = {v: i for i, v in enumerate(sorted(used), 1)}

        def lit(x):
            return index[x] if x > 0 else -index[-x]

        units = sorted(set(self.constraints) - {T})
        nc = len(units) + sum(len(self.args[v]) + 1 for v in gates)
        with open(path, 'w') as f:
            for line in comments:
                print('c', line, file=f)
            for v, name in names.items():
                if v in index:
                    print('c', name, index[v], file=f)
            print('p cnf', len(index), nc, file=f)
            for v in reversed(gates):
                z = index[v]
                xs = [lit(x) for x in self.args[v]]
                f.write(''.join(f'{-z} {x} 0\n' for x in xs))
                f.write(str(z) + ' ' + ' '.join(str(-x) for x in xs) + ' 0\n')
            for x in units:
                f.write('0\n' if x == F else f'{lit(x)} 0\n')
        return len(index), nc


class Histories:
    """Positions reachable after a given sequence of White replies.

    Each state includes the previous position for simple ko. Keep all legal
    Black moves, without testing which ones win within the deadline.
    """

    def __init__(self, rows):
        self.board = Board(rows)
        self.moves = lru_cache(maxsize=50_000)(self.replies)

    def setups(self, points, k):
        for size in range(k+1):
            for extra in combinations(points, size):
                pos = self.board.setup(extra)
                if self.board.valid(pos):
                    yield pos, None

    def replies(self, pos, ko):
        board = self.board
        result = []
        for i, cell in enumerate(pos):
            if cell != '.':
                continue
            b = board.play(pos, ko, 'X', i)
            if b is None or b[board.target] != 'O':
                continue
            result.append((None, (b, b)))  # White passes.
            for j, stone in enumerate(b):
                if stone == '.' and (w := board.play(b, pos, 'O', j)) is not None:
                    result.append((j, (w, b)))
        return result

    def advance(self, states):
        children = defaultdict(set)
        for state in states:
            for reply, after in self.moves(*state):
                children[reply].add(after)
        return children


class Game(Circuit):
    def __init__(self, rows, *, compact=False, fixed_chain=False, liberty_bound=False,
                 track_chain=False, reachable=False):
        super().__init__()
        self.compact = compact
        self.liberty_bound = liberty_bound
        self.n = n = len(rows)
        cells = ''.join(rows)
        if (n < 2 or any(len(row) != n for row in rows) or cells.count('@') != 1
                or set(cells) - set('XO@.?')):
            raise ValueError('expected a square board using XO.?, with one @ target')
        self.rows = rows
        self.target = cells.index('@')
        self.points = range(n * n)
        self.adj = [[j for j in (i-n, i-1, i+1, i+n) if 0 <= j < n*n
                     and abs(i % n - j % n) + abs(i // n - j // n) == 1]
                    for i in self.points]
        self.setup = {i: self.var() for i, s in enumerate(cells) if s == '?'}
        self.initial = ([self.setup.get(i, T if s == 'X' else F)
                         for i, s in enumerate(cells)],
                        [T if s in 'O@' else F for s in cells])
        self.opening = {}
        self.original = self.points
        self.histories = Histories(rows) if reachable else None
        if reachable:
            self.contract_target()
        self.track_chain = track_chain
        self.fixed = self.known_chain(self.initial[1]) if fixed_chain else set()

    def contract_target(self):
        # The original target chain survives intact or play ends. Its single
        # vertex touches every point that borders any stone of the chain.
        chain = self.known_chain(self.initial[1])
        self.original = [i for i in self.points if i not in chain or i == self.target]
        index = {i: j for j, i in enumerate(self.original)}
        self.target = index[self.target]
        index.update(dict.fromkeys(chain, self.target))
        self.points = range(len(self.original))
        edges = [set() for _ in self.points]
        for i, neighbors in enumerate(self.adj):
            edges[index[i]].update(index[j] for j in neighbors if index[j] != index[i])
        self.adj = [sorted(e) for e in edges]
        self.initial = tuple([v[i] for i in self.original] for v in self.initial)

    def known_chain(self, w):
        """White points joined to the target by stones known to be present."""
        chain = {self.target}
        todo = [self.target]
        while todo:
            for j in self.adj[todo.pop()]:
                if w[j] == T and j not in chain:
                    chain.add(j)
                    todo.append(j)
        return chain

    def reach(self, stones, seeds):
        """Which stones connect to a stone with a true seed?

        Eliminate a point by joining each pair of its neighbors through it
        if it is occupied. Propagate seeds through it too. In reverse order,
        each removed point can also reach a seed via a surviving neighbor.
        Edges exclude their endpoints. They test only the internal stones.
        """
        a, o = self.both, self.any
        active = [i for i in self.points if stones[i] != F]
        edges = {i: {j: T for j in self.adj[i] if stones[j] != F} for i in active}
        history = []
        for i in active:
            links = list(edges.pop(i).items())
            history.append((i, links, seeds[i]))
            for m, (j, e) in enumerate(links):
                del edges[j][i]
                via = a(stones[i], e)
                seeds[j] = o(seeds[j], a(via, seeds[i]))
                for p in range(m):
                    k, d = links[p]
                    edges[j][k] = edges[k][j] = o(edges[j].get(k, F), a(via, d))
        result = [F] * len(stones)
        for i, links, seed in reversed(history):
            result[i] = a(stones[i], o(seed, *(a(e, result[j]) for j, e in links)))
        return result

    def live(self, own, other):
        empty = [self.both(-x, -y) for x, y in zip(own, other)]
        return self.reach(own, [self.any(*(empty[j] for j in nb)) if own[i] != F
                                else F for i, nb in enumerate(self.adj)])

    def play(self, own, other, move, prev):
        """The caller tests vacancy. An all-false move is a pass."""
        a, o = self.both, self.any
        placed = [o(x, m) for x, m in zip(own, move)]
        remaining = self.live(other, placed)
        alive = self.live(placed, remaining)
        ok = a(*(o(-m, s) for m, s in zip(move, alive)))
        if prev is not None:
            # Simple ko. A pass is always allowed.
            different = o(*(z for colour, before in zip((placed, remaining), prev)
                            for x, y in zip(colour, before) if x != y
                            for z in (a(x, -y), a(-x, y))))
            ok = a(ok, o(different, -o(*move)))
        return placed, remaining, ok

    def target_boundary(self, b, w):
        seeds = [F] * len(w)
        seeds[self.target] = T
        group = self.reach(w, seeds)
        touches = [self.any(*(group[j] for j in nb)) for nb in self.adj]
        libs = [self.both(-b[i], -w[i], touches[i]) for i in self.points]
        return touches, libs

    def finish(self, b, w):
        # The last move wins iff the target chain has one liberty. Taking
        # the chain makes the move legal and cannot restore the prior board.
        return self.at_most(self.target_boundary(b, w)[1], 1)

    def last_defense(self, b, w, prev, required):
        """Test all White replies with one Black move left."""
        a, o = self.both, self.any
        touches, libs = self.target_boundary(b, w)
        # White may pass. A surviving chain therefore has exactly one liberty.
        self.constraints.append(o(-required, self.at_most(libs, 1)))

        # Only a move at the sole captured stone can restore the previous
        # board. Simulate that move and the extension, including simple ko.
        taken = [a(old, -now) for old, now in zip(prev[0], w)]
        single = self.at_most(taken, 1)
        recapture = [a(single, x) for x in taken]
        for reply in (libs, recapture):
            if all(x == F for x in reply):
                continue
            nw, nb, legal = self.play(w, b, reply, prev)
            self.constraints.append(o(-required, -legal, self.finish(nb, nw)))

        # Every other defense must capture a chain touching the target.
        # This gives the target another liberty, and is legal by capture.
        # Each such Black chain thus needs either a liberty already tested
        # above, or two distinct liberties. Two point indices differ in
        # some bit. For each bit, test reachability to both values.
        tested = [o(x, y) for x, y in zip(libs, recapture)]
        empty = [a(-x, -y) for x, y in zip(b, w)]
        safe = [F] * len(b)
        for bit in range((len(b)-1).bit_length()):
            reached = []
            for value in (0, 1):
                allowed = [empty[i] if ((i >> bit) & 1) == value else tested[i]
                           for i in self.points]
                seeds = [o(*(allowed[j] for j in nb)) for nb in self.adj]
                reached.append(self.reach(b, seeds))
            for i in self.points:
                safe[i] = o(safe[i], a(reached[0][i], reached[1][i]))
        self.constraints.extend(o(-required, -b[i], -touches[i], safe[i])
                                for i in self.points)

    def attack(self, b, w, prev, remaining, required, root=False, states=None):
        if required == F:
            return
        a, o = self.both, self.any
        if remaining == 1:
            self.constraints.append(o(-required, self.finish(b, w)))
            return
        if self.liberty_bound:
            # Against passes each Black move fills at most one current liberty.
            libs = self.target_boundary(b, w)[1]
            self.constraints.append(o(-required, self.at_most(libs, remaining)))
        move = [F if T in (b[i], w[i]) else self.var() for i in self.points]
        if root:
            self.opening = {self.original[i]: v for i, v in enumerate(move) if v != F}
        # Black never needs to pass. White could also pass, ending play.
        valid = a(o(*move), self.at_most(move, 1),
                  *(o(-x, a(-b[i], -w[i])) for i, x in enumerate(move)))
        bb, ww, ok = self.play(b, w, move, prev)
        self.constraints.append(o(-required, a(valid, ok)))
        defend = a(required, ww[self.target])
        if defend == F:
            return
        # Only the continuation under 'defend' sees these constants. Capture
        # and suicide above must still be tested on the unmodified board.
        # A surviving chain retains every connected extension. Use the
        # position before this Black move, separately for each reply history.
        chain = self.known_chain(w) if self.track_chain else self.fixed
        for i in chain:
            bb[i], ww[i] = F, T
        if self.compact and remaining == 2:
            self.last_defense(bb, ww, (w, b), defend)
            return
        children = self.histories.advance(states) if self.histories else None
        if children is not None and not children:
            # Every legal Black move here captures the target, if any exists.
            self.constraints.append(-defend)
            return
        passes = children[None] if children is not None else None
        self.attack(bb, ww, (bb, ww), remaining-1, defend, states=passes)
        for i in self.points:
            point = self.original[i]
            if children is not None and point not in children:
                continue
            guard = a(defend, -bb[i], -ww[i])
            if guard == F:
                continue
            reply = [F] * len(b)
            reply[i] = T
            nw, nb, legal = self.play(ww, bb, reply, (w, b))
            self.attack(nb, nw, (bb, ww), remaining-1, a(guard, legal),
                        states=children[point] if children is not None else None)

    def generate(self, path, k, depth):
        if depth < 1 or not 0 <= k <= len(self.setup):
            raise ValueError('invalid depth or setup budget')
        b, w = self.initial
        for colour, other in ((b, w), (w, b)):
            self.constraints.extend(self.any(-s, l) for s, l in
                                    zip(colour, self.live(colour, other)))
        self.constraints.append(self.at_most(self.setup.values(), k))
        states = self.histories.setups(self.setup, k) if self.histories else None
        self.attack(b, w, None, depth, T, root=True, states=states)
        names = {v: f'setup {i}' for i, v in self.setup.items()}
        names.update({v: f'first {i}' for i, v in self.opening.items()})
        return self.write(path, names, [f'tsumego {k} {depth}', *self.rows])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('board', type=Path)
    parser.add_argument('k', type=int)
    parser.add_argument('depth', type=int)
    parser.add_argument('output', type=Path)
    parser.add_argument('--compact', action='store_true',
                        help='use chain liberties for the last White defense')
    parser.add_argument('--fixed-chain', action='store_true',
                        help='keep the original target chain on surviving branches')
    parser.add_argument('--track-chain', action='store_true',
                        help='keep the target chain including known White extensions')
    parser.add_argument('--reachable', action='store_true',
                        help='contract the target and expand only reachable White histories')
    parser.add_argument('--liberty-bound', action='store_true',
                        help='bound target liberties by remaining Black moves')
    args = parser.parse_args()
    game = Game(args.board.read_text().splitlines(), compact=args.compact,
                fixed_chain=args.fixed_chain, liberty_bound=args.liberty_bound,
                track_chain=args.track_chain, reachable=args.reachable)
    print(*game.generate(args.output, args.k, args.depth))
