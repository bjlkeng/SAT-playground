# Six to eight Black moves

Does a longer capture deadline give us hard SAT Competition instances that
fit in memory? We found positions where Black first wins in six, seven or
eight moves. Eight moves allow up to fifteen individual plays. All fourteen
CNFs fit under the 16,000 MiB address space limit, including the largest
at 60.48 million clauses.

1. Search for diagrams on which increasing the deadline by one changes the
   answer. Check each by direct play, trying every legal setup until a win
   or exhaustion. Reuse answers for repeated positions.
2. On the same 3×3 board compare two ways of expanding White's choices into
   ordinary SAT. Both use the compact final defense. One keeps the original
   target chain fixed while it survives. The other also tracks extensions,
   the White stones that have joined that chain on this branch.
3. With the second encoding, vary the layout, deadline and setup budget
   on 4×4. Time MiniSat separately from generation and checking. Compare
   every answer with direct play.

## How the eight-move position works

```text
    A B C D
 4  @ O O O
 3  O ? ? O
 2  ? ? O O
 1  X ? O O
```

1. In this 4×4 position White's marked stone at A4 is connected to every
   other white stone. Black has A1 and can add up to three setup stones.
   Choose B3, A2 and B2. That leaves C3 and B1 empty.
2. Black plays B1. White can play C3, taking all five black stones. This
   leaves Black needing seven more moves. We also tested that position
   separately with A1 optional and no other setup allowed. Even allowing
   A1, six moves fail. With A1 empty, seven suffice.
3. Let `s` mean that play reaches a later defense on this branch with A4
   still alive. Let `w` mean C3 is white at that defense. Because A4 and
   C3 belong to one chain, `¬s ∨ w` holds. A reply at C3 would require
   `s ∧ ¬w`. The generator can omit this reply each time. It checks
   Black's capture and move legality **before** making that substitution.
   A disconnected White stone can still be captured separately.

Here is one line of the winning strategy. White's other legal choices,
including passes, can change which Black move wins. The SAT formula allows
a separate continuation for each reply.

| Round | Black | White | Liberties of the target after White |
| ---: | --- | --- | --- |
| 1 | B1 | C3 | B3, A2, B2, B1 |
| 2 | B2 | A2 | B3, A1, B1 |
| 3 | B1 | pass | B3, A1 |
| 4 | B3 | A1 | B3, B2, B1 |
| 5 | B2 | pass | B3, B1 |
| 6 | B3 | B1 | B3, B2 |
| 7 | B3 | B2 | B3 |
| 8 | B3 captures | — | — |

## What made the formulas expensive?

On the 3×3 board Black has C1 and may add two stones. Both encodings ask
the same question. Seven moves fail. Eight suffice.

| Black moves | Original chain only | MiniSat | With extensions | MiniSat |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 1,495,074 clauses | 7.07 s | 154,207 clauses | 0.38 s |
| 7 | 9,575,246 clauses | timeout at 120 s | 425,624 clauses | 1.07 s |
| 8 | 60,479,901 clauses | timeout at 220 s | 1,078,585 clauses | 2.94 s |

Each extra move multiplied the original clause count by 6.3 to 6.4.
Tracking extensions reduced that factor to 2.8 and then 2.5. At eight
moves the original CNF took 1.41 GB on disk. Peak resident memory was
6.67 GiB for generation and 8.40 GiB for MiniSat. The smaller one took
20.7 MB on disk, 162 MiB to generate and 151 MiB to solve. MiniSat spent
18.82 CPU seconds parsing the large formula and 173.45 simplifying it.
Most of the 220 seconds went into those two steps.

On 4×4, the more open six-move diagram was harder for MiniSat than either
eight-move budget. All eight rows below use the encoding with extensions.
The direct answer is the outcome of the game.

| Diagram | Extra stones allowed | Black moves | Direct answer | Clauses | MiniSat |
| --- | ---: | ---: | --- | ---: | ---: |
| Ledge | 1 | 5 | UNSAT | 2,149,042 | 8.72 s |
| Ledge | 1 | 6 | SAT | 18,570,612 | timeout at 175 s |
| After White C3 | 1 | 6 | UNSAT | 401,676 | 1.06 s |
| After White C3 | 1 | 7 | SAT | 1,237,546 | 3.70 s |
| Bay | 3 | 6 | UNSAT | 662,779 | 1.85 s |
| Bay | 3 | 7 | UNSAT | 2,302,191 | 8.75 s |
| Bay | 3 | 8 | SAT | 6,989,520 | 31.69 s |
| Bay | 2 | 8 | UNSAT | 6,989,526 | 31.95 s |

The ledge has nine points outside the original White chain. The bay has six.
That leaves many more potential White replies at each turn on the ledge.
MiniSat spent 5.57 CPU seconds parsing and 48.17 simplifying the six-move
ledge instance. It reached at least 11,330 conflicts before the timeout.
For the bay, changing the budget by one at eight moves flipped the answer
with just six clauses' difference in size. This is a useful pair for
testing whether a solver can both find a strategy and rule one out.

Direct search took under 0.06 seconds per question, testing at most 26
legal setups. The game tree can stop at the first refuting White reply
or the first winning Black move. The CNF has to describe alternative
replies before the solver picks a setup. These measurements show rapid
growth in the expansion. They do not establish exponential growth in
solver time or hardness for direct search. For harder constructions,
screen for many legal setups and many distinct positions visited by
direct search before spending memory on deeper expansions.

## Checks and reproduction

MiniSat finished eleven of the fourteen runs. Every answer agreed with
direct play. We checked each of its three SAT models against all clauses
and independently tested the decoded setup and first move against all
legal White defenses. MiniSat did not produce UNSAT proofs. Timeouts
are recorded separately from the results of the Go search.

We also took the direct win for the 3×3 timeout at eight moves. Place
C3 and C2, then play B1. For each legal White reply history, choose a
winning continuation by direct play. Set the corresponding move variables
and evaluate the gates in definition order. The resulting assignment
satisfied all 60,479,901 clauses. MiniSat was given no setup or opening
in any timed run.

Run these commands from the repository root. The second command reuses
results keyed by the position, the board before the opponent's last move
for simple ko, the remaining depth and any forced opening. Use a fresh
output path. Substitute a free CPU on a different machine.

```sh
taskset -c 35 python3 tools/tsumego/encode.py --compact --track-chain \
    tools/tsumego/boards/bay4.txt 3 8 /tmp/bay4-d8-k3.cnf
taskset -c 35 python3 tools/tsumego/direct.py --cache tools/tsumego/boards/bay4.txt 3 8
taskset -c 35 python3 tools/tsumego/test_tsumego.py
```

[All measurements](deep.tsv) give the diagram stem, depth in Black moves,
maximum extra black stones, fixed black stones and encoding. Use
`--compact --fixed-chain` for `fixed` and `--compact --track-chain` for
`tracked`. The two options for the chain are alternatives. If both are
specified, tracking includes the original chain. The earlier generators
and defaults remain available.

One run per CNF on logical CPU 35 of the same Xeon host as the first pilot.
MiniSat 2.2.1-8build1 used default options. The machine was shared. Some
layout selection also ran on that CPU during generation of the largest
file. Generation and search times are elapsed seconds. MiniSat's parsing
and simplification times are CPU seconds included in its elapsed time.
Memory columns show peak resident memory in KiB. One timed-out process
has only a lower bound from a sample. A dash means unavailable or no
stone. The setup and opening are from direct search, numbered from zero
at top left in row order. The direct time excludes finding an opening
for display. Local files are in `log/tsumego-678-2026-12-25/`.
The Beads task is `SAT-playground-vhb`.
