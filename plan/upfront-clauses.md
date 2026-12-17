# Does adding all short module clauses before the first decision save time?

The [earlier experiment](live-clause-ranking.md) waited 1,000 conflicts
and added at most 512 clauses. Could the solver save more work by
using all the clauses from the start?

**Yes on gm28sparrc.** Adding every eligible clause upfront saved
about half the CPU time or more there on the two fresh seeds. Total
CPU time on shared answers fell 31.8% against the control in the same
executable. One formula accounted for 93% of the saving. No configuration
answered the hard multiplier within the larger budget.

## Experiment fixed before running

1. Use the six 2025 training formulas in the [earlier ranking
   experiment](live-clause-ranking.md) with fresh seeds 10 and 11.
   Keep its work limits except on gm16spctrc. Double that limit to
   observe a longer search. Exclude the exploratory seed 0 run.
2. Compare the released solver, a control in the private executable
   and all eligible clauses added by that executable immediately after
   preprocessing. Use the same core for all three runs of a case and
   reverse the order on the second seed.
3. Take every new three-literal consequence from one round of the
   [module rule](short-resolution.md). Require insertion at the root
   before any decision. Check that no candidate was dropped by the
   insertion limit. Keep the parents. Do not sample assignments.
4. Compare answers first. Compare CPU time, elapsed time and total work
   on cases answered by all three. Report separately the first 1,024
   decisions, or the shorter interval before a simplification. Include
   generation and proof writing. Check models, proofs and insertions
   separately. No holdout, large benchmark or default change.

| Formula | Work limit in millions |
|---|---:|
| gm16spctrc | 1,600 |
| gm28sparrc | 1,400 |
| mp1 | 700 |
| intel047 | 950 |
| s38417 | 350 |
| x9 | 125 |

## Separate follow-up selected after seeing one result

The first gm28sparrc run at seed 11 gave a large saving. Repeat all
three configurations on that formula at seeds 8 and 9. These are the
two seeds from the earlier experiment with later insertion. Include
the other training formula with the same encoding name, gm16sparrc,
at those seeds with a limit of 250 million work units. Keep all four
cases out of the primary totals.

On gm28sparrc the earlier experiment changed two things at once.
It waited until 1,000 conflicts and kept only 512 clauses. For a
separate comparison, also test the first 512 upfront and all eligible
clauses at 1,000 conflicts on seeds 8 and 9. Compare work with the
earlier queue ranking at those seeds. Candidate sets can change during
search, so the comparison is between insertion policies.

## What the solver adds

Consider two clauses containing a private variable `h`. It only occurs
inside one small module. The other variables can occur elsewhere.

1. Take `(¬h ∨ x ∨ z) ∧ (h ∨ ¬y ∨ z)`. Resolve on `h`, combining the
   two clauses on its opposite signs. Add `x ∨ ¬y ∨ z` and keep both
   parents. Every model already satisfies the new clause.
2. Suppose later that `x = 0` and `y = 1`. The two parents reduce to
   `¬h ∨ z` and `h ∨ z`. With `h` open, neither is unit. The new clause
   immediately forces `z = 1`.
3. The first addition on gm28sparrc at seed 11 was exactly this form.
   Two clauses in the original input give the following derivation.
   The numbers are input variable numbers.

```
(28 ∨ 81589 ∨ ¬81603) ∧ (81589 ∨ 81603 ∨ ¬81588)
                      ↓ resolve on 81603
                28 ∨ 81589 ∨ ¬81588
```

After six decisions, 81589 was false and 81588 was true. This clause
forced 28 true. Each subsequent use of the clause after backtracking
counts as another assignment. Some assignments might also have been
made by ordinary propagation a few steps later.

### Which clauses qualify?

Preprocessing is the simplification done before ordinary search. At
the end of preprocessing the solver scans the remaining formula once,
using the same module finder as the previous experiment. Each module
has two to eight private variables and at most eight other variables.
Both parents must have three literals and share one literal with the
same sign. The only private variable in each parent must be the one
removed by resolution. Keep only consequences on three distinct
variables. Remove duplicates and clauses already present.

The solver uses the existing queue order to attach the clauses. The
order does not decide which clauses to keep. The driver rejects a run
if even one new clause failed to fit under the private build's limit
of 4,096. It also checks for zero decisions, zero conflicts, decision
level zero and no skipped clause. There is no second round. Ordinary
simplification and clause deletion can remove additions later.

### How to read the measurements

- `stock` runs the released solver. `plain` and `block` use the same
  private binary with the same counters. Only `block` finds and inserts
  clauses. Use `plain` to separate the effect of insertion from a change
  of binary. All three write proofs during solving.
- A tick is the solver's estimate of work. Total work includes
  preprocessing, search, simplifications during search, and the cost
  charged for finding and inserting clauses. This last estimate is
  [uncalibrated](short-resolution.md#cost-and-correctness-checks).
  The search propagation counter covers a subset of this work.
- Work PAR-2 charges the measured total work for an answer and twice
  the agreed work limit for an unfinished run. Compare CPU seconds and
  elapsed seconds on shared answers. The limits were in work units, so
  an unfinished run gives no time to a solution. The shared machine
  makes small time differences hard to interpret.
- The counters for specific clauses stop after 1,024 decisions or
  earlier if a simplification might move them. Two searches can make
  different decisions. For example, forcing `z` can change which
  variable the solver next decides on and which clauses it learns.

## The six training formulas

Each configuration gave the same ten answers. Timings and work in the
first three numeric columns cover those ten only. The last column also
includes the two cases that reached their work limits. Work figures
are in millions of ticks.

| Configuration | CPU seconds | Elapsed seconds | Work | Work PAR-2 total |
|---|---:|---:|---:|---:|
| Released solver | 167.50 | 168.96 | 4,138.16 | 10,538.16 |
| Control in the private build | 168.75 | 169.94 | 4,138.16 | 10,538.16 |
| All clauses upfront | 115.09 | 116.91 | 3,383.14 | 9,783.14 |

Relative to the released solver, CPU time fell 31.3% and elapsed time
30.8% on common answers. The reduction in work was 18.2% on those
answers and 7.2% with the penalties for unfinished cases included.
Against the private control the added clauses saved work in five
completed cases and cost work in five. Excluding gm28sparrc, time fell
from 85.99 to 82.44 CPU seconds and work fell 5.8%.

Here are the [primary results](../benchmarks/rl/upfront_clauses_2026-12-16.tsv).
In each pair of numbers seed 10 comes first. Negative changes in total
work mean less work than the private control. Clause counts are per run.

| Formula | Added | Control CPU seconds | Upfront CPU seconds | Change in total work |
|---|---:|---:|---:|---:|
| gm28sparrc | 3,849 | 37.26 / 45.50 | 16.56 / 16.09 | −33.83% / −41.92% |
| intel047 | 45 | 22.70 / 21.66 | 21.04 / 19.87 | −10.25% / −11.84% |
| s38417 | 45 | 5.42 / 5.14 | 5.26 / 5.04 | −1.20% / +0.44% |
| mp1 | 0 | 14.48 / 14.42 | 14.27 / 14.79 | +0.46% / +0.45% |
| x9 | 0 | 1.00 / 1.17 | 1.00 / 1.17 | +0.03% / +0.03% |
| gm16spctrc | 3,286 | Limit / limit | Limit / limit | Both reached 1,600 million |

### Where the savings came from

1. **gm28sparrc.** At its first decision the control had spent 380.67
   million ticks. Over the next 1,024 decisions, propagation alone
   used another 199.19 million. The solver still had only 713 conflicts.
   It had therefore spent at least 579.86 million ticks before it
   could have reached the earlier insertion point. With all clauses
   upfront the whole refutation took 502.91 and 486.21 million ticks.
2. In those first 1,024 decisions, 1,335 distinct added clauses
   propagated or caused a conflict. They forced 43,510 assignments,
   including the example with variable 28. Propagation work fell from
   199.19 to 17.74 million ticks. Finding and inserting the clauses
   cost another 14.92 million ticks, about 68 ms of CPU time. The
   reduction persisted over the full search. Propagation work fell
   from 367.54 to 98.42 million and from 444.30 to 82.28 million.
   The solver made more decisions, over 71,000 versus about 4,400,
   but propagated far fewer literals.
3. **gm16spctrc.** On both seeds the first 1,024 decisions reproduced
   the exploratory seed 0 result. Propagation used 10.96 million
   ticks versus 17.50 million, a 37.4% reduction. The saving of
   6.54 million was smaller than the generation charge of 10.05
   million. All six runs reached the 1,600 million tick limit.
   At that limit search propagation used 46 million fewer ticks on
   seed 10 and 61 million more on seed 11. This describes how the
   solver divided the budget. It gives no time to a solution.
4. **Other formulas.** On intel047 six of the 45 clauses were used in
   the first window, forcing eight assignments. Nearly all the savings
   came later. On s38417 none of the 45 clauses propagated during the
   first window, which included only one conflict. The small difference
   in total work changed sign with the seed. On mp1 and x9 the scan
   found nothing. Only its charge changed total work.

The early measurements within each formula repeat across seeds.
For example, the split multiplier's 23,931 assignments in each early
window are observations of the same initial search. Treating repeated
propagations or seeds as separate formulas would overstate the evidence.

## Checks on the earlier seeds

The [follow-up](../benchmarks/rl/upfront_followup_2026-12-16.tsv) used
the same protocol with seeds 8 and 9. All four cases gave checked
refutations in all three configurations. The two formulas use the
same naming scheme but behaved differently.

| Formula | Seed | Added | Control CPU seconds | Upfront CPU seconds | Control work, millions | Upfront work, millions |
|---|---:|---:|---:|---:|---:|---:|
| gm28sparrc | 8 | 3,849 | 43.35 | 15.50 | 837.16 | 494.28 |
| gm28sparrc | 9 | 3,849 | 35.94 | 17.46 | 734.14 | 516.89 |
| gm16sparrc | 8 | 1,073 | 2.00 | 2.19 | 91.19 | 98.16 |
| gm16sparrc | 9 | 1,073 | 1.99 | 2.19 | 91.19 | 98.16 |

On the smaller gm16sparrc, the private control had already spent
89.67 million ticks before its first decision. Just 1.52 million
remained to finish the proof. Finding and adding clauses alone cost
2.60 million. Search propagation then rose from 1.51 to 5.91 million.
Both seeds took the same number of decisions, 275 without insertion
and 592 with it. Both searches ended before the observation window
could reach 1,024 decisions.

### Did the timing or the number of clauses matter?

Both mattered on gm28sparrc. Each entry below is total work in millions
of ticks to a checked refutation. The [four additional runs](../benchmarks/rl/upfront_timing_2026-12-16.tsv)
complete the comparison using the [earlier 512-clause runs](../benchmarks/rl/live_ranking_2026-12-16.tsv)
and the follow-up just above. The control work counters and proof
files reproduced exactly. Compare work across these runs, since the
timings were collected at different times on a shared host.

| Insertion policy | Seed 8 | Seed 9 |
|---|---:|---:|
| None | 837.16 | 734.14 |
| 512 at 1,001 conflicts | 786.43 | 894.06 |
| All 3,839 at 1,001 conflicts | 762.52 | 762.52 |
| 512 upfront | 792.75 | 631.11 |
| All 3,849 upfront | **494.28** | **516.89** |

1. At each insertion time the 512 clauses were exactly the first
   512 of the full list. The full list changed between the two times.
   The later insertion came after 657.09 million ticks. On both seeds,
   adding all clauses upfront finished the proof before then.
2. Even among the two upfront runs, the cost of the first 1,024
   decisions gave the wrong prediction. With 512 clauses, propagation
   took 3.74 million ticks and the solver reached 41 conflicts. With
   3,849 it took 17.74 million and reached 357 conflicts. The full
   list then finished with less total work at both seeds.

## Decision

The [wider experiment](upfront-wide.md) on December 17 gave 79
answers against 80 in 84 pairs. Keep the released default unchanged.
The following was the decision after the initial pilot.

Keep upfront insertion as a candidate for a wider test when resources
permit. Keep it disabled in the released solver. The effect on
gm28sparrc held on four seeds. The opposite result on gm16sparrc
shows that the encoding name and the number of eligible clauses alone
are poor reasons to enable it. Both the formulas and the follow-up
cases were selected. The aggregate saving is not an estimate for a
competition run. No large run or holdout evaluation was started.

## Cost and checks

All 18 models, 12 refutations and 14,450 insertions in the primary
comparison passed their checks. All 12 control runs reproduced the
released solver's work counters and proof files. The control and
insertion runs agreed on work and proof bytes up to insertion. For
mp1 and x9 all counters after subtracting the scan charge and all
proof files agreed through the end.

Across 12 insertion runs the scan and insertion took 0.36 CPU seconds
and added 125,754 proof bytes. Peak resident memory was 230.0 MiB with
insertion and 230.2 MiB for the control. On the ten shared answers the
main proof files totaled 77.10 MB with insertion and 91.30 MB for the
control. Validation took 427.9 versus 21.2 elapsed seconds. Most of the
extra time was a separate check that replayed every proof step through
insertion on intel047, even though both SAT models had already checked.
This extra audit is separate from checking a final SAT model or UNSAT
proof. The solve times above include proof writing and exclude validation.

Across all 52 new runs, the checks covered 18 models, 28 refutations
and 32,996 insertions. Six runs ended without an answer. The control
and released builds matched on all 16 cases with both configurations.
The 202 private unit tests, 15 toy cases, nine smoke tests and checks
for truncated or late insertion passed. Both earlier ranking tables
reproduced byte for byte with the shared reporting code.

## Reproduction

Start at the repository root with the 2025 training inputs and proof
checkers available. The following commands run sequentially on one core.
The experiment ran seed 10 followed by 8 on CPU 34 and seed 11 followed
by 9 on CPU 35 of a shared Intel Xeon Gold 6154 host. Each solver and
its proof checker ran on the same core with a 16,000 MiB address space
limit. Only the six original inputs and one extra training input were
used. The scripts select filenames from the training split.

```bash
set -e
ulimit -v 16384000
taskset -pc 35 "$$"
export CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1
bash tools/smoke_test.sh solver/13-kissat-rs
python3 tools/live_ranking.py build
cargo test --offline --locked --manifest-path log/d96-37/private/Cargo.toml --bin sat-solver
python3 tools/live_ranking.py selftest
python3 tools/upfront_clauses.py selftest
python3 tools/upfront_clauses.py run 10 3ec81fc 09cd83e 6e13978 546f8e0 0876c51 a708837
python3 tools/upfront_clauses.py run 11 a708837 0876c51 546f8e0 6e13978 09cd83e 3ec81fc
python3 tools/upfront_clauses.py report
python3 tools/upfront_clauses.py followup 8
python3 tools/upfront_clauses.py followup 9
python3 tools/upfront_clauses.py report --followup
python3 tools/upfront_clauses.py timing 8
python3 tools/upfront_clauses.py timing 9
python3 tools/upfront_clauses.py report --timing
```

The [driver](../tools/upfront_clauses.py) uses the
[existing private build](../tools/live_ranking.py) and the
[short clause generator](../tools/short_resolution.rs). The [solver
wrapper](../tools/short_resolution.py) checks the answer before saving
a completed run. A refutation must pass the full proof check. A model
must satisfy every original clause. For each insertion run the wrapper
checks the bytes of the inserted clauses and separately verifies the
proof through the last insertion, even if search ends without an answer.

Logs and proofs are under `log/upfront-2026-12-16/`. In the tables
`work` covers the whole run, `search_ticks` the part spent on search
propagation. `generation` covers discovery and insertion in ticks and
`us` measures that operation in CPU microseconds. `wall_s` covers the
solver process, `check_wall_s` the subsequent checks. `proof_bytes`
is the size of the main proof file. `inserted_bytes` is the part that
records the new clauses. Fields from `decisions` through `first_unit`
cover the initial observation window. In particular `ticks` is
propagation work in that window, `units` counts assignments directly
forced by added clauses and `used` counts distinct added clauses that
propagated or caused a conflict. Zeroes for these fields on the
released build mean the counters were absent.

Solver 13 at `b6d9ce5`. Bead `SAT-playground-d96.42`.
