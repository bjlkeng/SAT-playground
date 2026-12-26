# More playable points and more setup choices

Can MiniSat take more than 30 minutes on a Go capture problem even when
Black has only four moves? We increased the number of points open to play
and the number of legal choices of Black setup stones.

1. Start with a single White stone on 6×6. Leave its four neighbors
   empty at setup. Allow up to five black stones anywhere else.
   Add a row at the bottom and a column on the right to get the first
   7×7 case. The target stays the same distance from the top and left.
2. Change the 7×7 position to a pair of white stones with ten fixed
   black stones near the corners. Allow six more black stones.
3. Enumerate legal setups in increasing order of size and play out the
   game directly. Compare with MiniSat on the full CNF. No opening,
   setup or result of direct play is supplied to MiniSat.

The deadline allows up to seven turns, including three White replies.
White can pass. Every dot is empty at setup and playable afterwards.
Each question mark allows a black setup stone. The marked white stone
and its whole connected chain must be captured.

## Two setup variables that must be true

On the right, the target chain starts at D5 and E5. A liberty is an
empty point next to the chain.

```text
     Single stone           Pair of stones
    A B C D E F G           A B C D E F G
 7  ? ? ? ? ? ? ?        7  X ? ? ? ? X X
 6  ? ? . ? ? ? ?        6  ? ? ? . ? ? X
 5  ? . @ . ? ? ?        5  ? ? . @ O . ?
 4  ? ? . ? ? ? ?        4  ? ? ? . ? ? ?
 3  ? ? ? ? ? ? ?        3  ? ? ? ? ? ? ?
 2  ? ? ? ? ? ? ?        2  X ? ? ? ? ? X
 1  ? ? ? ? ? ? ?        1  X X ? ? ? X X
```

1. If White passes every turn, each Black move fills at most one
   liberty. Four liberties on the right must be empty at setup
   (D6, C5, F5 and D4). That leaves no move to fill E6 or E4.
2. Write `x` and `y` for setup stones on E6 and E4. The argument
   gives two implied unit clauses `(x)` and `(y)`. For a toy budget
   of two and one other choice `z`, the clause `¬x ∨ ¬y ∨ ¬z`
   then forces `¬z`.
3. The actual budget is six. With `x` and `y` true, at most four of
   the remaining 31 points can be chosen. That leaves
   1 + 31 + 465 + 4,495 + 31,465 = 36,457 setups out of 1,391,842.
   Eight win against every defense. On the left the target always
   starts with four liberties. The same test retains every setup.

Direct search uses this test. The CNF encodes the setup budget with
auxiliary variables and checks play against all defenses. We did not add
the two implied unit clauses.

## Results

Both 7×7 formulas kept MiniSat searching for over 30 minutes, even after
allowing for reading and simplifying the input. All three formulas are SAT.

| Board | Open points | Setup sites | Legal setups | Wins | Clauses | MiniSat elapsed | Peak RAM |
| --- | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| 6×6 single | 35 | 31 | 206,368 | 16 | 34,405,248 | SAT in 12m 20s | 5.07 GiB |
| 7×7 single | 48 | 44 | 1,235,994 | 16 | 107,907,248 | Timeout at 37m 30s | 15.99 GiB |
| 7×7 pair | 37 | 33 | 1,391,842 | 8 | 75,650,753 | Timeout at 35m 20s | 11.16 GiB |

Open points are counted before placing the optional stones. For example,
the winning setup below on the pair leaves 31 empty points at the first
move. All winning setups use the full budget and need all four moves
against best defense.

1. The single-stone boards have the same 16 winning setups, measured
   from the top left. Adding the row and column multiplied the number of
   legal setups by 6.0 and the number of clauses by 3.1. Both changed,
   so this comparison cannot isolate their effects.
2. The pair is the better first benchmark for a machine with a memory
   limit. Under a 16,000 MiB address space limit it reached 25,745
   conflicts or more. The 7×7 single returned INDETERMINATE during
   simplification at that limit. A new run of the same file under
   30,000 MiB reached at least 17,096 conflicts. A timeout gives a lower
   bound. The two time limits do not establish which would finish first.
3. On the 7×7 single, MiniSat spent 300.28 CPU seconds reading and
   simplifying. On the pair it spent 218.68. Both had reported at
   least 250 conflicts by 317 and 231 wall seconds respectively, leaving
   over 31 minutes of search in each run. The solver used one logical
   CPU throughout. Generation and verification were timed separately.
4. Direct play with one bit per point took 4.04 CPU seconds to enumerate
   the single-stone 7×7 setups and 0.25 seconds for the pair. The simple
   test above rules out over 97% on the pair. These are hard CNFs for
   this MiniSat build. The original Go questions are easy for direct
   search. Other SAT solvers may also solve the CNFs faster.

## Checks and reproduction

For the single stone on 7×7, place B7, C7, D6, B4 and D4. Open at B5.
For the pair, place B7, C6, E6, C4, E4 and F4. Open at F5. The Python
Go checker confirmed every listed winning setup against all defenses.
For each timeout we used direct play to choose a winning Black move
after each relevant White history, evaluated the gates and verified
every clause of the resulting model. The 6×6 model came from MiniSat
and passed both the clause check and direct play.

The following commands generate the same compact CNFs. They keep
the surviving target chain on each branch. The option that enumerates
reachable positions during generation was left off because so many
setups are possible. For the two larger files the local generator
also disabled Python's cyclic garbage collector and cleared the gate
lookup table just before writing. The gate list and variable ordering
are unchanged.

```sh
cd tools/tsumego
taskset -c 35 python3 encode.py --compact --track-chain boards/dash6.txt 5 4 /tmp/dash6-d4-k5.cnf
taskset -c 35 python3 encode.py --compact --track-chain boards/offset7.txt 5 4 /tmp/offset7-d4-k5.cnf
taskset -c 35 python3 encode.py --compact --track-chain boards/side7.txt 6 4 /tmp/side7-d4-k6.cnf
```

To reproduce the setup counts with the slower Python checker, run this
from the same directory. The first count includes every legal setup.
The second drops positions with more than four liberties.

```python
from itertools import combinations
from pathlib import Path
from direct import cached_board

for name, k in [('dash6', 5), ('offset7', 5), ('side7', 6)]:
    g = cached_board(Path('boards', name + '.txt').read_text().splitlines())
    sites = [i for i, c in enumerate(g.diagram) if c == '?']
    legal = kept = wins = 0
    for size in range(k + 1):
        for extra in combinations(sites, size):
            pos = g.setup(extra)
            if g.valid(pos):
                legal += 1
                if len(g.group(pos, g.target)[1]) <= 4:
                    kept += 1
                    wins += g.wins(pos, 4)
    print(name, legal, kept, wins)
```

[Raw results](open.tsv) include the separate memory retry. The setup and
opening columns give one verified example per board. Points start at
zero at the upper left in row order. A dash means unavailable. The
conflict lower bounds come from the last progress reports. CPU and
resident memory are from the solver process including exit. Elapsed
time uses the harness cutoff for timeouts. The direct time covers all
setups and is repeated for the retry, as are the generation figures.

MiniSat 2.2.1-8build1 ran with defaults on CPU 35 on a shared machine.
The three diagrams are [dash6](boards/dash6.txt), [offset7](boards/offset7.txt)
and [side7](boards/side7.txt). Local CNFs, logs, models, the fast direct
search and compressed inputs are in `log/tsumego-open-2026-12-25/`.
The experiment is `SAT-playground-j77`.
