# Go capture positions that took over 30 minutes

Could solver 13 finish a compact instance in 30 to 60 minutes on one
core? The [8×8 step](boards/step8.txt) took 53 minutes 36 seconds and
the [13×13 frame](boards/frame13.txt) took 41 minutes 44 seconds. Both
returned SAT. We kept the [original 20](suite.md) unchanged.

1. Time the six remaining cases in that set. Check each model against
   every clause. Decode the setup and opening and play out the game
   against every legal White defense, including pass.
2. Estimate the number of clauses for [56 more positions](wide-screen.tsv)
   from 6×6 to 19×19. Change the chain, open points, fixed stones, setup
   sites and deadline. Select positions with different shapes near
   100 to 200 million clauses. Test budgets near the fewest stones
   needed to win by direct play.
3. Generate four complete CNFs with the same compact encoding. It tracks
   the known White chain separately for each reply history and tests the
   last defense using liberties. It adds no bound on the target's
   liberties before the last defense.
4. Run solver 13 with defaults on the unmodified CNFs. Check every returned
   model as in step 1. Compare the outcomes with direct Go play. Run
   MiniSat separately to test the one-minute cutoff.

## What one stone changes

A liberty is an empty point next to the target chain. Suppose there are
four liberties and Black has three moves. Let a, b, c and d be the setup
variables on those points. Assume a budget of one and no other sites.

1. White can always pass. Black must fill at least one liberty during
   setup. That implies the clause `a ∨ b ∨ c ∨ d`.
2. Set `a` true. The budget implies `¬a ∨ ¬b`, `¬a ∨ ¬c` and `¬a ∨ ¬d`.
   Propagation sets all three other variables false.
3. Black must play on a remaining liberty. If the opening fills b,
   White can defend with c and d still empty. With a budget of two,
   Black could fill both a and b before playing, leaving a spare move.

These clauses are consequences of the game and the budget. The direct
checker uses the pass argument. We did not supply it to either solver.

The [19×19 comb](boards/comb19.txt) has 127 liberties and 296 setup sites.
With a budget of 124, all setup stones and Black's opening must fill
distinct liberties. All White stones belong to the target, so this opening
cannot capture anything. A White move cannot recreate the setup because it
adds a white stone. Thus the setup and opening matter to the first defense
only through the two remaining liberties. This leaves 127 × 126 / 2 =
8,001 positions to check.

| First successful White defense tried | Positions |
| --- | ---: |
| Extend on one of the two liberties | 1,673 |
| Pass | 0 |
| Play elsewhere | 6,328 |

Each position has a legal White reply that defeats every continuation
within the remaining two Black moves. The order above matters. Another
reply may work too. This is an exhaustive check of the Go position.
Solver 13 timed out, so we have no checked clausal proof for this CNF.

With 125 stones, fill every original liberty except B19 and C19, counting
rows from the bottom and columns from the left. Open at B19. Direct
play confirms the win. We constructed a full model from this strategy
and checked it against the CNF. Solver 13 found a different win.

## Solver 13 measurements

All six outstanding cases returned SAT and passed both checks. Together
with the earlier runs, all 20 took less than 15 minutes each on solver 13.

| Original position | Budget | Black moves | Elapsed | Conflicts | Peak GiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 6×6 single | 5 | 4 | 4m 08s | 14,964 | 4.14 |
| 6×6 turn | 7 | 4 | 5m 24s | 20,568 | 3.41 |
| 6×6 knee | 4 | 12 | 8m 24s | 30,397 | 4.34 |
| 7×7 angle | 6 | 4 | 10m 06s | 21,307 | 7.77 |
| 5×5 shelf | 4 | 5 | 11m 29s | 34,214 | 7.26 |
| 5×5 slide | 6 | 5 | 14m 56s | 58,353 | 5.72 |

Three of the four new CNFs took longer than 30 minutes. Two finished
within an hour. The 19×19 pair differs by 276 clauses.

| New position | Budget | Black moves | Clauses | Result | Elapsed | Conflicts | Peak GiB |
| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 19×19 comb | 125 | 3 | 107,561,569 | SAT | 8m 33s | 1,677 | 12.05 |
| 13×13 frame | 39 | 4 | 172,387,725 | SAT | 41m 44s | 35,856 | 19.58 |
| 8×8 step | 9 | 5 | 203,871,965 | SAT | 53m 36s | 83,723 | 23.68 |
| 19×19 comb | 124 | 3 | 107,561,293 | Timeout | 83m 20s limit | 20,319 | 12.53 |

On the step the solver found the same nine stones and opening as the
direct search. The direct search found no win with eight setup stones.
On the frame the solver found a different strategy. For all three SAT
inputs we also checked complete models constructed from direct play.

The first progress lines with nonzero conflicts came at 212 CPU seconds
on the step, 184 on the frame and 411 on the tighter comb. All three
still ran for over 30 minutes after that point. These intervals include
simplification during search. The tighter comb made 18.58 billion
propagations, compared with 6.73 billion on the step. A conflict count
alone does not measure the cost of these positions.

## MiniSat screen

MiniSat 2.2.1-8build1 reached the 75-second cutoff on all four new
files, with a 30,517 MiB address space limit. The [MiniSat measurements](wide-minisat.tsv)
give a lower bound on total time. Parsing alone took 58.83 CPU seconds
on the step and 45.38 on the frame. We cannot infer a minute of search
from this screen.

Under the [2026 benchmark criteria](https://satcompetition.github.io/2026/benchmarks.html),
the step, frame and 125-stone comb pass both local timing tests. The
124-stone comb exceeds the one-hour threshold for the participant's
solver. The first two are the strongest candidates for the 30-to-60-minute
range. The original set already has 19 cases meeting both tests.

## Limits and interpretation

We used the [2026 Main Track limits](https://satcompetition.github.io/2026/tracks.html)
as a guide. All tasks ran sequentially on logical CPU 35 on a shared
host. Solver 13 had a 5,000-second elapsed limit and an address space
limit of 32,000,000,000 bytes. Peak GiB is resident memory. Address space
also includes allocated regions that are not resident. The solver's
memory checks declined some optional simplification work on both the
step and the frame. Both finished under the cap. Changing the cap can
change which simplifications run.

The [run data](wide-times.tsv) include CPU seconds, peak memory in KiB
and the decoded opening and setup, numbered from zero in row order
from the top left. Only the 124-stone run requested proof logging.
The timeout row includes about a second for shutdown. Generation and
checking are separate. One run per case gives no estimate of run-to-run
variation. The comb comparison changes both budget and proof logging.

The [size screen](wide-screen.tsv) records estimates in millions of
clauses. Slashes separate rows. For each sampled White history, sample
six, four or three non-pass replies at each expanded level for deadlines
of three, four or five Black moves respectively. Weight the new clauses
by the number of possible branches including pass divided by the sample
size at each level. Treating passes like other replies and sharing gates
only among sampled histories can both affect the estimate. On five
previously generated cases the estimates differed by up to 11%.
The sampled budget can differ from the final one. Only the four files in
the [separate manifest](wide.tsv) have full measured sizes.

## Reproduce

Run from the repository root with one available CPU. Without `--wide`,
the generator still uses the original twenty files. The four extra
files need about 14.4 GB uncompressed. The last command includes the
exhaustive 19×19 defense check.

```sh
ulimit -v 31250000
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-extra --wide
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-extra --wide --check-only
taskset -c 35 python3 tools/tsumego/test_tsumego.py --comb19
```

The local measurements, solver copy, models and separate archive are
under `log/tsumego-wide-2026-12-26/`. The Beads task is `SAT-playground-cnz`.
