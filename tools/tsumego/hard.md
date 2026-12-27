# Ten more Go positions over 30 minutes

Can we find another ten compact Go capture problems that keep solver 13
busy for over 30 minutes on one core? We found six with checked SAT
models and four that reached 5,000 seconds. The [original 20](suite.md)
and the [four earlier additions](wide.md) stay separate.

1. Vary board size, the shape of the connected White chain, the points
   available for setup, the budget and the deadline. Estimate the size
   by sampling reply histories as in the [earlier search](wide.md).
2. Generate twelve complete CNFs. The compact encoding keeps track of
   the surviving target chain, including known White extensions. It
   tests the last defense using liberties. All earlier White replies
   are expanded, including pass. Each Black move can depend on the
   replies that precede it.
3. Run solver 13 with defaults on one file at a time. Use the same
   executable as in the previous search. Supply no winning setup or
   strategy. Check models clause by clause, then check the decoded
   setup and opening by direct play against every legal reply.
4. Keep ten runs over 1,800 seconds with either a checked result or
   a timeout. Check the four timed-out positions separately by
   exhaustive play. Run MiniSat on the ten selected files.

## When only two liberties can remain

A liberty is an empty point next to the target chain. Suppose it starts
with five liberties. Let `a` through `e` be their setup variables. Black
can place two stones, then has three moves.

1. White can pass every turn. Black must fill at least two liberties
   during setup. Any four of the five variables therefore have a true
   member. Two implied clauses are `a ∨ b ∨ c ∨ d` and `a ∨ b ∨ c ∨ e`.
2. Set `a`, `b` and `c` false. Propagation on these clauses sets `d`
   and `e` true. Black has used the whole setup budget. If Black opens
   at `a`, White now faces a chain with liberties `b` and `c`.
3. The same position results if Black instead sets up at `a` and `d`,
   then opens at `e`. All White stones belong to one chain, so Black
   has captured nothing. The next White move adds a stone and cannot
   restore the setup. These histories allow exactly the same replies.

The four timeouts have this form. The setup budget is three below the
number of liberties. The direct checker uses the argument above. We did
not add these implied clauses to the benchmark CNFs. For L liberties it
suffices to check L × (L − 1) / 2 positions after Black's first move.

| Board | Liberties | Setup budget | Pairs checked | Pairs where White escapes |
| --- | ---: | ---: | ---: | ---: |
| [17×17](boards/stem17.txt) | 81 | 78 | 3,240 | 3,240 |
| [19×19](boards/spear19.txt) | 97 | 94 | 4,656 | 4,656 |
| [19×19](boards/rake19.txt) | 115 | 112 | 6,555 | 6,555 |
| [19×19](boards/teeth19.txt) | 157 | 154 | 12,246 | 12,246 |

White can prevent capture on all 26,697 positions. Each successful
defense was checked against every possible continuation by Black
within the deadline. The Go results predict UNSAT. Solver 13 timed out
on these inputs and produced no complete proof of UNSAT.

## Measurements

Every solve took at least 51 minutes, and every timeout stayed under
the memory cap. The budget is the maximum number of black setup stones.
Moves count Black turns. Peak memory is resident memory.

| Board | Budget | Moves | Clauses | Solver 13 | Elapsed | Conflicts | Peak GiB |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| [6×6](boards/bank6.txt) | 6 | 5 | 217,789,762 | SAT | 60m 24.4s | 119,472 | 25.61 |
| [7×7](boards/stair7.txt) | 3 | 6 | 135,209,358 | SAT | 57m 51.8s | 166,146 | 14.90 |
| [8×8](boards/steps8.txt) | 2 | 6 | 137,834,654 | SAT | 53m 27.7s | 179,705 | 14.70 |
| [9×9](boards/arm9.txt) | 18 | 4 | 186,689,167 | SAT | 51m 26.3s | 60,504 | 22.72 |
| [10×10](boards/ledge10.txt) | 24 | 4 | 170,871,752 | SAT | 52m 17.9s | 44,677 | 17.57 |
| [12×12](boards/border12.txt) | 34 | 4 | 209,615,487 | SAT | 60m 00.3s | 47,574 | 20.82 |
| [17×17](boards/stem17.txt) | 78 | 3 | 114,787,138 | Timeout | 5,000s limit | 64,918 | 15.32 |
| [19×19](boards/spear19.txt) | 94 | 3 | 178,087,024 | Timeout | 5,000s limit | 29,271 | 15.39 |
| [19×19](boards/rake19.txt) | 112 | 3 | 167,192,869 | Timeout | 5,000s limit | 25,529 | 15.51 |
| [19×19](boards/teeth19.txt) | 154 | 3 | 88,839,585 | Timeout | 5,000s limit | 19,704 | 10.55 |

The smallest CNF timed out with 20.3 billion propagations. The largest
finished after 7.9 billion. The solver made fewer conflicts on the
smallest, but each conflict cost much more on average. Board size and
clause count alone are poor guides here. All four timeouts share the
same tight budget and three-move deadline. They measure related cases.

The [timings](hard-times.tsv) give the first CPU time reported with a
nonzero conflict count. Every run continued for at least 47 CPU minutes
after that line. This interval includes simplification during search.
Setup and opening points are numbered from zero in row order starting
at the top left. A dash means no model was returned.

For example, on the 6×6 the model places setup stones at 13, 14, 26,
27, 28 and 29. Black opens at 7. The model satisfies all 217,789,762
clauses. The direct checker confirms that with this setup and opening,
Black can force capture by its fifth move. The checker can choose new
continuations, so it independently tests the setup and opening.

## What we excluded

- Solver 13 found a checked SAT model for a 15×15 single-stone problem
  in 300.6 seconds with 919 conflicts, despite its 154.5 million clauses.
- A different 7×7 with a budget of eight and five moves returned UNSAT
  in 3,468.4 seconds. Direct play agreed. The proof checker reached its
  1,800-second limit. We stopped a second, streaming check after 5,000
  seconds with about 6% of the proof read. We kept the proof locally
  and excluded this result from the ten.

The [later UNSAT search](unsat.md) produced separate, checked proofs
for that 7×7 and for the 17×17 timeout above. It kept the original
timings and the original result of each full run.

## Limits

We ran on logical CPU 35 of an Intel Xeon Gold 6154. Each solver 13
run had a 32,000,000,000-byte address space limit and a 5,000-second
elapsed limit, following the
[2026 Main Track limits](https://satcompetition.github.io/2026/tracks.html).
The solver skipped some optional simplifications near the memory limit.
Only the four timeouts in the selected ten ran with proof logging.
Elapsed times include reading the CNF and writing the result. The timeout
records include up to two seconds for shutdown. Generation and checking
are separate. These are single runs on a shared machine.

## One-minute and one-hour checks

MiniSat 2.2.1-8build1 reached the 75-second limit on all ten files with
a 30,517 MiB address space limit. The [MiniSat timings](hard-minisat.tsv)
include reading the file. The nine reported parse times span 24.07 to
57.49 CPU seconds. On the 6×6 MiniSat had yet to report a parse time.
This check gives a lower bound on total elapsed time only.

Using the [2026 benchmark criteria](https://satcompetition.github.io/2026/benchmarks.html)
as a guide, four pass both local timing checks. MiniSat took over one
minute and solver 13 finished within an hour on the 7×7, 8×8, 9×9 and
10×10. The 12×12 is borderline at 3,600.307 seconds elapsed and 3,597.013
CPU seconds. The 6×6 exceeded an hour on both clocks. Keep all six for
the 30-minute target, and count the four clear cases for competition
planning.

## Reproduce

Run from the repository root on one available logical CPU. The ten files
take 39,227,143,613 bytes uncompressed. The timeout selection includes the
four above and the earlier [124-stone 19×19](wide.md), totaling
15,891,131,003 bytes. It does not register them in any benchmark suite.

```sh
ulimit -v 31250000
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-hard --hard
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-hard --hard --check-only
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-timeouts --timeouts
taskset -c 35 python3 tools/tsumego/test_tsumego.py --hard
```

The [manifest](hard.tsv) records sizes and SHA-256 hashes. The last
command also checks the six recorded openings and four sets of defenses.
Local logs, models, the solver copy and archives are under
`log/tsumego-ten-2026-12-26/`. The solver binary has SHA-256
`8aeaaad36b9edbb3731bb6c8300a16c6f1dc3e727e9434a7efec41f00482b4aa`.
The Beads task is `SAT-playground-teo`.
