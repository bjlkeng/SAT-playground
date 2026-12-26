# Nine to fifteen Black moves on larger boards

Can we get hard SAT instances by increasing both the Go board size and
the capture deadline? We tried 5×5, 6×6 and 7×7 boards. The deadlines
count Black moves, so fifteen allow up to 29 individual turns.

1. Screen connected White chains with five to eleven points outside the
   chain. Vary the fixed black stones and the points where Black can add
   stones. Keep diagrams where Black needs the extra turns against best
   defense. Verify the minimum deadlines by direct play.
2. Compare two compact encodings on identical 5×5 questions. Both skip
   points known to be in the surviving target chain and use the compact
   final defense. One also skips reply histories that are impossible
   under legal play and represents the initial target chain as one vertex.
3. Use the second encoding to vary the deadline, setup budget and shape.
   Time MiniSat without hints about the setup or the winning strategy.
   Check the results separately on the boards.

## Why a second setup stone can save five moves

The 7×7 pool has a fixed black stone at G7. Black can add stones on
question marks. Dots must be empty at setup but remain playable.

```text
    A B C D E F G
 7  @ O O O O ? X
 6  O O O O O . ?
 5  O O O O ? ? .
 4  O O O O O O O
 3  O O O O O O O
 2  O O O O O O O
 1  O O O O O O O
```

1. Let `x` and `y` be the setup variables for F7 and F5. At budget one
   the clause `¬x ∨ ¬y` excludes placing both. The five legal setups
   (no extra stones or any one of the four) all fail at thirteen moves.
   At fourteen, placing F5 and opening at F6 works.
2. At budget two, choose both and open at F6. One defense starts with
   White G5, Black G6 and White E5. White has captured all five black
   stones, including the fixed stone. G7 is now playable again.
3. Black wins within seven more moves against every continuation from
   there. The full strategy also covers other defenses to the opening.
   No legal setup at this budget wins within eight moves.

The six-point shape on the 6×6 steps board behaves differently. Each of
the first three increases from one setup stone to four saves one move.
With four, place C5, B4, C4 and B3. Here is a defense that takes the full
twelve moves. A dash in the last row means the target has been captured.

| Round | Black | White | Black stones taken by White |
| ---: | --- | --- | ---: |
| 1 | C3 | A4 | 5 |
| 2 | C4 | pass | 0 |
| 3 | C5 | pass | 0 |
| 4 | B4 | pass | 0 |
| 5 | C3 | B3 | 4 |
| 6 | C4 | pass | 0 |
| 7 | C5 | pass | 0 |
| 8 | B4 | C3 | 3 |
| 9 | C4 | pass | 0 |
| 10 | C5 | B4 | 2 |
| 11 | C5 | C4 | 1 |
| 12 | C5 | — | — |

## Which histories reach the CNF?

The extra option takes advantage of two properties of these diagrams.

1. Connected stones are captured together. All stones initially joined to
   the marked one are present until the problem ends. Replace the chain
   by one vertex adjacent to the union of its outside neighbors. A move
   on a point of that initial chain never occurs in continued play.
   The CNF comments still use the original point numbers.
2. Starting from all legal setups within budget, maintain a set of
   possible positions for each White reply history. Include the previous
   position to check simple ko, the ban on immediately restoring a board.
   Try every legal Black placement. From each position where the target
   survives, try every legal White reply including pass. Group the
   resulting positions by White's reply. Skip only replies that never
   occur. In particular, a reply that is legal for just one Black move
   still needs a branch. Its legality condition in the CNF remains.

For example, if only setup `x` allows the reply and the continuation
must satisfy `z`, we still need `¬x ∨ z`. If no setup allows it, the
condition on `z` disappears. This step never tests which player wins.
The setup and Black moves are still SAT choices. These are ordinary
DIMACS formulas with White replies expanded, as in the earlier runs.

## Measurements

Both 5×5 runs with the previous compact encoding timed out at 85 seconds.
At nine moves and two extra stones, MiniSat reached at least 4,924
conflicts on 13,799,049 clauses. The smaller encoding used 296,969 clauses
and took 0.83 seconds. At ten moves and one extra stone the reduction was
from 33,178,733 to 292,816 clauses. The larger formula timed out before
MiniSat reported completing simplification. The smaller took 0.81 seconds.
A model constructed from direct play satisfied every clause of each
timed-out 5×5 formula.

All rows below use the smaller encoding. Zero wins means there is no
setup at this budget that guarantees capture by the deadline. The win
counts cover all legal setups up to the budget, including the empty
choice of extra stones when it is legal.

| Board | Black moves | Budget | Winning setups / legal | Clauses | MiniSat |
| --- | ---: | ---: | ---: | ---: | ---: |
| bend5 | 9 | 2 | 9 / 16 | 296,969 | 0.83 s |
| bend5 | 10 | 1 | 5 / 6 | 292,816 | 0.81 s |
| knee6 | 12 | 4 | 1 / 16 | 37,130,766 | timeout at 210 s |
| pool7 | 9 | 1 | 0 / 5 | 13,792,491 | 81.43 s |
| pool7 | 9 | 2 | 1 / 11 | 17,653,338 | timeout at 120 s |
| step6 | 12 | 4 | 9 / 57 | 3,849,416 | 13.88 s |
| step6 | 13 | 3 | 14 / 42 | 3,655,940 | 12.51 s |
| step6 | 14 | 1 | 0 / 7 | 2,691,156 | 9.95 s |
| step6 | 14 | 2 | 5 / 22 | 3,338,166 | 12.65 s |
| step6 | 15 | 1 | 2 / 7 | 2,739,889 | 9.50 s |
| trail7 | 11 | 1 | 2 / 5 | 500,167 | 1.48 s |

On the steps board, reducing the budget from four to one and increasing
the deadline from twelve to fifteen **reduced** the formula from 3.85 to
2.74 million clauses. At budget four, 57 legal setups contribute possible
replies. At budget one, only seven do. A second way to see this is to
keep the budget at one. Increasing the deadline from fourteen to fifteen
added just 48,733 clauses. It changed the result from UNSAT to SAT.

The most useful pair for comparing solvers is the 7×7 pool. Both
questions allow nine Black moves. At budget one, MiniSat proved UNSAT in
81.43 seconds with 5,931 conflicts. At budget two, it timed out at
120 seconds after at least 7,486 conflicts. Parsing and simplification
took 47.53 and 58.92 CPU seconds, respectively. Both runs spent a
substantial part of their time in search. The second formula has exactly
one winning setup among eleven legal choices, the F7 and F5 example above.

Compare the two 6×6 diagrams at twelve moves with four extra stones.
The steps board leaves six points outside the target chain. The knee
leaves seven. The knee also has one fixed black stone and only four
optional points. Of sixteen legal setups exactly one wins. MiniSat
timed out at 210 seconds on the knee, against 13.88 seconds on the
steps board. It spent 131.12 CPU seconds parsing and simplifying the
knee formula and reached at least 7,486 conflicts. The knee has
37,130,766 clauses. Generation peaked at 5.14 GiB and MiniSat at
4.68 GiB. The layout and fixed stones both changed,
so the difference cannot be attributed to one extra point alone.

Larger boards can still have very small games. The five diagrams leave
only five to seven points outside the target chain, and at most 57 legal
setups at the tested budgets. Direct search took less than 0.15 CPU
seconds per question. Repeated positions can reuse an answer, and a
single refuting White reply suffices to rule out a Black move. The CNF
represents many possible histories before the solver chooses a setup.
The timings show how hard the formulas are for MiniSat. They do not
establish exponential growth or difficulty for exhaustive Go search.

## Answer checks

We enumerated all legal setups on the five diagrams for 27 combinations
of diagram, deadline and budget, including the shorter deadlines used to
test minimality. A separate C++ search representing the board as bit sets
agreed with Python on both the legal and winning setup totals. The
reachability filter uses the Python move rules. Its correctness is also
tested against small positions with the filter off.

All completed MiniSat runs agreed with direct play. Every SAT instance has
a model checked against all clauses. We replayed each decoded setup and
opening by direct search against all legal White replies. For the SAT
timeouts, we used winning strategies from the Go search to set the move
variables and evaluated the CNF gates. These checks are outside the
MiniSat times. The regression suite also passed 14,661 CNF queries.

For the two UNSAT cases we constructed proofs from direct Go search.
MiniSat did not emit proofs. For each legal Black choice, take a White
reply that refutes it. Exclude a losing sequence of choices by a clause
containing their negations. For example, after setup literal `x`, if
Black must choose between `a` and `b`, deriving `¬x ∨ ¬a` and `¬x ∨ ¬b`
allows us to derive `¬x` by unit propagation under `x`. Invalid moves
also need to be excluded. Repeat up to the empty clause. The proof checker
accepted both proofs on the measured CNFs. The proof for the pool used
5,866 clause additions, the one for the steps board 38,323. Each uses
reverse unit propagation, where assuming the negation of a proposed
clause must produce a conflict.

## Reproduce the comparison

Run from the repository root. Substitute a free CPU on a different host.
Use separate output paths for the two encodings.

```sh
taskset -c 35 python3 tools/tsumego/encode.py --compact --track-chain \
    tools/tsumego/boards/bend5.txt 2 9 /tmp/tracked-bend5-d9-k2.cnf
taskset -c 35 python3 tools/tsumego/encode.py --compact --track-chain --reachable \
    tools/tsumego/boards/bend5.txt 2 9 /tmp/reachable-bend5-d9-k2.cnf
taskset -c 35 python3 tools/tsumego/direct.py --cache tools/tsumego/boards/bend5.txt 2 9
taskset -c 35 python3 tools/tsumego/test_tsumego.py
```

[Measurements](large.tsv) give the diagram stem, Black moves, maximum
additional stones, fixed black stones and number of setup points.
`tracked` and `reachable` refer to the two commands above. Direct search
reuses results for repeated positions. Its CPU time ends at the first
winning setup or exhaustion. Finding the displayed opening is outside
that time. The legal and winning setup totals use complete enumeration.
The setup and opening come from direct play. Point numbers start at
zero at the top left in row order. A dash means unavailable or no
stone. A lower bound on conflicts is the last MiniSat progress report.

All jobs were pinned to logical CPU 35 on the same Xeon host as the first
pilot. The address space limit for each generator and solver was 16,000 MiB.
Peak resident memory is in KiB. Generation times are elapsed seconds and
include sharing this CPU with other preparation work on some inputs.
MiniSat 2.2.1-8build1 ran once per CNF with default options. Its elapsed
time excludes generation and checking. Parsing and simplification use CPU
seconds included in that time. The host was shared. These are selected
examples and small local time limits, with no competition hardware claim.
Local inputs, models and logs are in `log/tsumego-large-2026-12-25/`.
The Beads task is `SAT-playground-rjr`.
