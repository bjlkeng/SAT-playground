# Longer capture deadlines

Can a change in setup or one more Black move make a small Go construction
hard for MiniSat? We kept the [compact encoding](README.md#can-the-same-question-use-fewer-clauses)
fixed throughout. The deadline counts Black moves. Five moves allow up to
nine individual plays.

## An example on 4×4

```text
    A B C D
 4  ? . O ?
 3  ? @ O ?
 2  ? ? ? ?
 1  ? X ? .
```

The target is B3. Its chain includes C3 and C4. The black stone at B1 is
fixed. Put up to K additional black stones on question marks. The two
dots are forced empty only at setup.

1. The chain starts with six liberties, B4, D4, A3, D3, B2 and C2.
   Let the five Boolean setup variables for those points other than B4
   be `a,b,c,d,e`. B4 must stay empty at setup.
2. With three Black moves left, a winning setup must satisfy
   `a+b+c+d+e ≥ 3`. Otherwise White can just pass. With a total budget
   of three this leaves only ten choices. All fail.
3. With four moves the same argument requires at least two of the five.
   Now there are 70 legal setups to check at budget three, including
   setups that spend a stone elsewhere. White refutes every one.
4. With five moves, put the three setup stones on A2, B2 and C2.
   Black opens at D2, leaving all four liberties of the chain open.
   One line in which White holds out until Black's fifth move is below.
   Direct search checked the other legal defenses as well.

| Round | Black | White | Liberties after White |
| ---: | --- | --- | --- |
| 1 | D2 | B4 | A4, D4, A3, D3 |
| 2 | A4 | A3, capturing A4 | A4, D4, D3 |
| 3 | D3 | C1 | A4, D4 |
| 4 | D4 | Pass | A4 |
| 5 | A4, capturing the target | — | — |

## Experiment

1. Change the shape and budget at three moves on four 5×5 diagrams.
   `center5` and `flank5` differ only in two preplaced black stones.
   `edge5` moves the target to an edge. `hook5` gives it two connected
   white stones. Bracket the minimum budget with opposite answers.
2. Raise the deadline to four on the center and edge diagrams. In
   `dash5`, leave all four neighbors of the center empty at setup, so
   none can be filled before play. Test the role of a larger white
   chain on a 6×6 board with a ring of twelve white stones.
3. Screen 200 small layouts by direct play. Select the 4×4 example for
   the change in its minimum budget at each deadline. On this board,
   vary the deadline with three setup stones and also test the budgets
   immediately above and below the change in answer at each depth.
4. Time generation and MiniSat separately. Check the result by direct
   play. Enumerate setup sizes starting at the smallest that can beat
   passes. For equal sizes, try setups covering more liberties first.
   Reject illegal setups. At each Black turn, if the chain has as many
   liberties as Black has moves, only a move on a liberty can win.
   Try White extensions first, then pass and the other legal replies.
   Stop at the first win or when all candidates are exhausted.

## What got harder?

**The deadline made the largest difference.** Keeping the 4×4 board and
three-stone budget fixed, the two successive increases multiplied the
clause count by 15.0 and 14.8. Another Black move introduces an earlier
White turn whose replies have to be represented separately. This is
consistent with exponential growth in the encoding at these depths.
Three points do not establish an exponential law for solving time.

| Black moves | Extra stones | Clauses | Generation | MiniSat | Direct play |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 54,880 | 0.12 s | UNSAT in 0.125 s | UNSAT in 0.002 s |
| 4 | 3 | 822,040 | 1.90 s | UNSAT in 2.20 s | UNSAT in 0.115 s |
| 5 | 3 | 12,126,017 | 32.93 s | Timeout at 175 s | SAT in 2.11 s |
| 5 | 2 | 12,125,993 | 32.71 s | UNSAT in 37.25 s | UNSAT in 0.64 s |

**One stone can change search time at almost identical size.** The last
two formulas differ in size by 24 clauses. With two setup stones,
MiniSat spent 33.66 CPU seconds parsing and simplifying and made 3,090
conflicts. With three, it spent 33.05 CPU seconds on the same tasks and
passed 17,000 conflicts before the timeout. The 4×4 minimum budgets were
five, four and three extra stones respectively for three, four and five
Black moves. The fixed stone at B1 is outside the budget.

**Layout changes which positions need the extra move.** At three moves,
the minimum budgets on the 5×5 boards were four in the center, two
with the two flanking stones in place, two at the edge and seven on
the hook. All sixteen 5×5 three-move runs took under a second each.

| Board | Extra stones | Three moves | Four moves |
| --- | ---: | --- | --- |
| 5×5 center | 5 | SAT in 0.84 s | SAT in 68.54 s |
| 5×5 edge | 1 | UNSAT in 0.75 s | SAT in 75.30 s |
| 5×5 center with four forced open points | 6 | Impossible by passes | UNSAT in 99.47 s |
| 6×6 ring | 18 | UNSAT in 0.57 s | UNSAT in 29.83 s |

Only the edge case in this table switches to a win. At the edge, set up
B4 and open at D4. On the 5×5 board with all four original liberties forced
open, the six setup stones must go elsewhere. Direct search checked
60,460 legal setups in 25.99 seconds. The three-move entry there is a
deduction. No CNF was timed for that entry.

The ring leaves 24 points outside the original white chain, just like
the single white stone on 5×5. Its four-move CNFs had 6.28 million
clauses. MiniSat took 17.22 seconds at 16 stones and 29.83 at 18. Direct
search went from 3,025 to 36,245 legal setups and from 2.47 to 28.48
seconds. Neither budget won. With 19 stones Black could win in three
moves. The longest MiniSat runs were on smaller boards.

## Checks and candidate instances

MiniSat finished 30 of 31 runs. All 30 answers agreed with direct play.
Including the timeout, direct play found 18 wins and 13 losses. These
checks are independent of the SAT encoding. The UNSAT answers here
were checked by exhaustive play. MiniSat emitted no proofs.

For the 4×4 timeout, we also built a full SAT model. A separate solver
13 run with the setup and opening fixed timed out at 85 seconds. Instead,
we chose a winning continuation by direct search at each required Black
turn, evaluated the CNF generator's gates and assigned unused choices false.
The checker verified all 12,126,017 clauses of the original CNF and
replayed the decoded setup and opening. This check used the known
strategy and is excluded from the solver timings.

We timed solver 13 on the original four-move edge formula without giving
it the setup or opening. With structural preprocessing disabled
(`--structclauses=0`), it found the B4 setup and D4 opening in 31.84
seconds. Its model and the Go replay passed. MiniSat took 75.30 seconds.
The solvers had similar conflict counts (4,033 and 3,991 respectively)
and very different propagation counts (62 million and 276 million).
This is a single comparison using a nondefault solver 13 setting.

Four formulas took MiniSat at least 60 seconds. The local archive
`tsumego-candidates.tar.gz` contains the four CNFs only. The edge
and hook require the extra move. The center with five setup stones
already has a three-move solution. The center with four forced open
points is an UNSAT example. For another batch, select positions by a
change in the minimum budget between deadlines and check both sides
of that budget. The 4×4 results show why only looking at clause counts
misses large timing differences.

## Reproduce one row

Run from the repository root. These commands use one logical CPU on the
measurement host. Pick an available CPU on another machine.

```sh
taskset -c 35 python3 tools/tsumego/encode.py --compact --fixed-chain \
    tools/tsumego/boards/hook4.txt 3 5 /tmp/hook4-d5-k3.cnf
taskset -c 35 python3 tools/tsumego/direct.py tools/tsumego/boards/hook4.txt 3 5
```

[All measurements](depth.tsv) list the diagram stem, Black moves, budget
and number of fixed black stones. Each CNF uses the two options above.
Times are in seconds. The MiniSat column records the solver's answer or
timeout. Its parsing and simplification times use CPU seconds, included
in the elapsed time. A dash means unavailable. Direct search reports its
own answer, the number of legal setups tested after the liberty bound
and the time to the first win or exhaustion. The setup and opening columns
record a witness from direct play, numbered from zero at top left in
row order. Finding an opening for display is outside the timed search.

One run per input on CPU 35 of the same Xeon host as the first pilot,
16,000 MiB per process, MiniSat 2.2.1-8build1 with default options.
The machine was shared. The layouts were selected for this experiment,
so the times give no estimate of how common hard positions are.
Local files are in `log/tsumego-depth-2026-12-25/`. The Beads task is
`SAT-playground-0un`.
