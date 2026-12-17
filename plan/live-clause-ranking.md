# Does adding the ranked clauses save solving time?

The [replay](clause-ranking.md) counted potential propagations. Would
using them in a real search make it faster? **Keep the default.** All
five configurations answered the same ten of twelve formula and seed
combinations. On those ten, adding clauses ranked by recent false pairs
took 4.05% more total CPU time than the control in the same executable.
The earlier queue ranking took 3.7% more. Neither deserves a large run
on this evidence.

## Pilot fixed before running the solver

1. Use two fresh seeds, 8 and 9, on six SAT Competition 2025 training
   instances. Keep all runs on a given instance and seed on one core.
   The hard split multiplier and the related multiplier previously
   admitted the full 512 clauses. The circuit s38417 previously admitted
   one, x9 none. Include two other SAT instances, mp1 and intel047, to
   see how far the rule applies.
2. Compare the released solver, the same search in a private build
   with counters, detection and ranking alone, and live insertion
   with each ranking. Reverse the order at the second seed. Include
   proof writing in solver times. Check proofs and models separately.
3. At the first decision after 1,000 conflicts derive the same short
   clauses as in the previous pilot. Keep both parents. Compare the
   previous queue ranking against the recent false pair score with
   queue tie breaking. Insert up to 512. No future decisions enter
   selection.
4. Compare total work and CPU and elapsed time on completed pairs.
   Report failures to solve separately. Include the added work and
   memory of the experiment. No default change or holdout data.

| Formula | Work limit in millions |
|---|---:|
| gm16spctrc | 800 |
| gm28sparrc | 1,400 |
| mp1, prefix 0876c51 | 700 |
| intel047, prefix 546f8e0 | 950 |
| s38417 | 350 |
| x9, prefix 6e13978 | 125 |

## What changes in search

Consider two clauses that share the private variable `h`.

```
(¬h ∨ x ∨ z) ∧ (h ∨ ¬y ∨ z)
```

1. Resolution on `h` gives `x ∨ ¬y ∨ z`. Keep both parents. The new
   clause is redundant, meaning every model of the formula satisfies it.
2. Suppose a sample has `x = 0, y = 1, z = 1`. Two literals in the new
   clause are false. Its score increases by one even though the third
   literal is true.
3. At selection suppose all three variables are open again. If the
   clause ranks in the first 512, attach it to the ordinary propagation
   lists. Later, `x = 0, y = 1` with `z` open forces `z = 1`. If the
   solver would have decided `z = 0`, its next decision changes. It can
   then learn different clauses and follow a different search.
4. The [earlier replay](clause-ranking.md) held all later assignments
   fixed. Here the solver continues with each new assignment. Count its
   actual work until an answer or the agreed limit.

## Implementation and checks

The [module rule](short-resolution.md) recovers blocks with two to eight
private variables and up to eight shared variables. It combines two
three-literal clauses with opposite signs of one private variable and
a common shared literal. It removes duplicates, including clauses
already present, and requires at least two unassigned literals so it
can attach both watches, the literals monitored for propagation.

- `stock` is the unmodified solver. `plain` is the same search in the
  private build, with counters. It provides the baseline for comparisons
  within a single binary. `scan-pairs` also collects the history, finds
  candidates and ranks them, leaving the formula unchanged.
- `block` inserts clauses using the earlier ranking. It prefers clauses
  with one currently false literal, then those with high priority in the
  decision queue. `pairs` sorts first by how often at least two literals
  were false together and uses the earlier ranking to break ties.
- Starting at 500 conflicts, sample the values of all literals every 16
  decisions and keep the last 64 samples. Clear the history if the
  signed mapping between internal and external variable numbers changes.
  With no matching history all scores are zero. Release the samples
  after the one round of selection.
- A tick is the solver's estimate of work. Each sample costs one tick per
  64 bytes for copying the values and comparing variable identities.
  Scoring costs three ticks per candidate per retained sample. The pilot
  limits sampling to eight million ticks, candidate generation and
  insertion to 50 million, and the sample storage to 64 MiB. The other
  charges follow the [earlier pilot](short-resolution.md#cost-and-correctness-checks).
  These weights have not been calibrated against CPU time.
- Include reading, preprocessing, search and proof writing in the times.
  Measure elapsed time around the solver process and take CPU time and
  peak resident memory from the solver. Time validation separately.
  Check each model against the original formula and each UNSAT answer
  with the full proof checker. Check each inserted clause against the
  proof bytes and verify the derivation through the last insertion,
  even when the run ends at its work limit.

## Results on six formulas

All 60 primary runs are in the [table](../benchmarks/rl/live_ranking_2026-12-16.tsv).
Each row in the summary below covers the same ten completed cases. The
peak is the largest resident memory observed over all twelve, in MiB.
The last column counts cases that used less or more work than the
private control. Work includes all sampling and generation charges.

| Configuration | CPU seconds | Elapsed seconds | Million ticks | Peak MiB | Less / more work |
|---|---:|---:|---:|---:|---:|
| Released solver | 137.94 | 138.72 | 3,902.6 | 228.5 | 0 / 0 |
| Private control | 137.55 | 138.48 | 3,902.6 | 228.6 | — |
| Detection and ranking only | 139.66 | 140.56 | 3,971.4 | 225.2 | 0 / 10 |
| Queue ranking with insertion | 142.65 | 143.70 | 4,059.4 | 226.2 | 2 / 8 |
| False pairs with insertion | 143.12 | 144.52 | 4,052.2 | 225.1 | 1 / 9 |

Relative to the released solver the pair rule used 3.8% more CPU time
and 4.2% more elapsed time. Giving every case equal weight by taking the
geometric mean of its CPU time ratios to the private control gave 1.026
for pairs and 1.024 for queue priority. The pair rule was faster in
two cases, slower in seven and tied in one to the reported 0.01 second.
One of its two wins was 0.01 seconds on x9 with no added clause.
The queue rule was faster in three, slower in six and tied in one.

Here are the CPU seconds for seeds 8 and 9, in that order. The two
columns on the right count inserted clauses. A dash means the cost of
sampling reached the limit before ranking. All three such runs still
paid for the samples.

| Formula | Control | Detection | Queue | Pairs | Queue added | Pairs added |
|---|---:|---:|---:|---:|---:|---:|
| gm28sparrc | 36.73 / 32.88 | 37.96 / 33.02 | 30.99 / 42.10 | 29.68 / 42.78 | 512 / 512 | 512 / 512 |
| intel047 | 14.12 / 20.85 | 14.52 / 20.90 | 18.88 / 16.98 | 14.33 / 21.82 | 235 / 101 | — / — |
| s38417 | 4.52 / 4.67 | 4.58 / 4.80 | 4.59 / 4.78 | 4.59 / 4.83 | 5 / 8 | 5 / — |
| mp1 | 10.57 / 11.56 | 10.68 / 11.56 | 10.61 / 12.08 | 11.18 / 12.27 | 0 / 0 | 0 / 0 |
| x9 | 0.71 / 0.94 | 0.70 / 0.94 | 0.70 / 0.94 | 0.70 / 0.94 | 0 / 0 | 0 / 0 |

### A real propagation and why it did not predict time

1. On gm28sparrc the 44th clause selected by recent pairs was
   `28 ∨ 81589 ∨ ¬81588` in input variable numbers. After three
   decisions it forced variable 28 true on both seeds. The other two
   literals were false, just as in the example with `z` above. The
   queue ranking had selected the same clause fourth.
2. Both rankings shared 472 of 512 clauses on each seed. In the next
   1,024 decisions, the pair rule's clauses propagated 1,419 times.
   Only two of its 40 positive scores supplied a propagation. The
   other 130 distinct clauses that propagated came from breaking ties.
   The queue ranking used 135 clauses for 1,418 propagations.
3. Generating, ranking and inserting with history cost 65 to 66 ms of
   CPU time per run. On seed 8, total search propagation work fell from
   444 to 401 million ticks. On seed 9 it rose from 337 to 491 million.
   The same early propagation counts preceded a 7.05 second gain and a
   9.90 second loss. Counting these propagations alone misses the cost
   of the later search.

### The hard multiplier

All ten runs on gm16spctrc stopped at the limit of 800 million ticks.
They contribute zero extra answers. A shorter run to this stopping
point gives no estimate of time to a solution. Here is the work for
search propagation in the first 1,024 decisions after selection, with
the number of assignments directly forced by added clauses. Repeated
propagations of the same clause count each time.

| Seed | Shared clauses out of 512 | Queue assignments | Pair assignments | Control, million ticks | Queue | Pairs |
|---|---:|---:|---:|---:|---:|---:|
| 8 | 362 | 7,330 | 8,486 | 21.74 | 25.46 | 25.87 |
| 9 | 75 | 8,224 | 13,028 | 24.56 | 24.32 | 24.37 |

The pair rule used more of its clauses than the queue rule on both
seeds, 201 versus 197 and 191 versus 148. These searches had already
diverged, so this cannot measure how many propagations the original
search would have missed. Even the better seed saved under 0.2 million
ticks of propagation with the pair rule in this window. Collecting the
history, generating the candidates and adding them cost over 11 million
ticks and 56 to 58 ms on each seed. Both rules found real consequences.
We saw no evidence that either repaid its cost here.

## Checks and follow-up measurements

1. A live run reproduced the earlier seed 0 selection of 512 clauses
   in order before either test seed ran. The private control matched the
   released solver in every work counter and proof file on all 12 cases.
   The proof up to insertion and the decision, conflict count and
   decision level at selection matched the control.
2. On the ten completed controls, subtracting the charges for detection
   left every counter and proof file unchanged. On the hard multiplier,
   detection reduced the work left for search. At seed 8 the limit
   interrupted variable elimination, changing the final proof deletions.
   I ran two extra controls with exactly the remaining budgets of
   788,353,059 and 788,148,072 ticks. Both matched detection in every
   adjusted counter and every proof byte. These controls are excluded
   from the timing comparison.
3. The primary runs produced 30 checked models and 20 checked UNSAT
   proofs. All 4,450 insertions passed a separate forward proof check,
   including those in the ten unfinished runs. The insertions occupied
   21,728 bytes in the queue proofs and 18,043 in the pair proofs.
   Across the ten completed cases, the main proof files totaled 79.92 MB
   for the control, 88.19 MB for queue priority and 80.01 MB for pairs.
   Validation including the extra checks took 20.0, 386.7 and 63.4
   elapsed seconds respectively. Most of the extra cost for queue
   priority was checking the proof up to insertion on intel047. These
   checks ran separately from the solver.

### What happens if sampling can run longer?

I raised only the sampling allowance from 8 to 48 million ticks in
a second private build. This covers copying on even the longest of
the three observed decision sequences at the measured cost per sample.
I kept the original total work limits. These three runs and the two
controls above are in a [separate table](../benchmarks/rl/live_ranking_diagnostics_2026-12-16.tsv).
I chose them after seeing the primary runs.

On intel047 the longer runs copied 2,194 and 1,224 assignments.
At selection the internal variable numbers no longer had the same
meaning. No sample survived the mapping check. Both runs therefore
selected exactly the queue rule's clauses in the same order. They
reproduced its proof files and used another 29.68 and 16.56 million
ticks respectively for sampling.

On s38417 at seed 9 the solver copied 3,446 assignments and retained
64. One candidate scored above zero. It already came first in the
queue ranking. All eight clauses fit, the order was unchanged and none
of them propagated in the next 1,024 decisions. Sampling and scoring
cost an extra 8.66 million ticks. On all three cases the counters after
deducting the extra work and the complete proof files matched the
queue run. The two models, one refutation and 344 insertions checked.

## Decision

Stop here. Both rankings increased total solving time. Only the two
multipliers had enough candidates for ranking to change which clauses
were kept. One stayed unsolved, and the other's gain reversed with the
seed. Six chosen formulas and two seeds cannot estimate performance on
the competition set. The host was shared. Even on mp1 the pair runs
differed in time from detection alone with identical work and proofs.
Do not use the small timing differences to choose between rankings.
Before another insertion experiment, look for a way to reduce the
subsequent search work consistently across seeds.

The [upfront experiment](upfront-clauses.md) subsequently removed both
the delay and the 512-clause selection limit. It compares the two
choices separately on gm28sparrc at the same seeds.

## Reproduction

Use the repository root with the 2025 competition inputs and the proof
checkers available. The commands below run sequentially. The pilot ran
seed 8 on CPU 34 and seed 9 on CPU 35 of a shared Xeon Gold 6154 host.
Each process had a 16,000 MiB address space limit. The seed 0 check
uses the scores produced by the [earlier replay](clause-ranking.md#reproduction).

```bash
set -e
ulimit -v 16384000
taskset -pc 35 "$$"
export CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1
bash tools/smoke_test.sh solver/13-kissat-rs
python3 tools/live_ranking.py build
cargo test --offline --locked --manifest-path log/d96-37/private/Cargo.toml --bin sat-solver
python3 tools/live_ranking.py selftest
python3 tools/live_ranking.py reproduce log/d96-41/0
python3 tools/live_ranking.py run 8 3ec81fc 09cd83e 546f8e0 6e13978 0876c51 a708837
python3 tools/live_ranking.py run 9 a708837 0876c51 6e13978 546f8e0 09cd83e 3ec81fc
python3 tools/live_ranking.py match 8
python3 tools/live_ranking.py match 9
python3 tools/live_ranking.py report
python3 tools/live_ranking.py build-long
python3 tools/live_ranking.py extended 8
python3 tools/live_ranking.py extended 9
python3 tools/live_ranking.py diagnostics
```

All 202 private unit tests, 15 toy cases and nine solver smoke tests
passed. The toys include an incorrect clause which the proof checker
must reject, a duplicate, a work limit and a memory refusal.

The [driver](../tools/live_ranking.py) writes proofs, solver logs and
tables under `log/d96-37/`. The [private build](../tools/short_resolution.py)
combines the [candidate generator](../tools/short_resolution.rs) and
[assignment history](../tools/clause_ranking.rs). The installed solver
and defaults are unchanged.

In the tables, `work` and `search_ticks` cover the whole run. The
second counts only search propagation work. The fields `sampling` and
`generation` are charges in ticks. The corresponding CPU times in
microseconds are `sample_us` and `us`. The latter includes insertion.
`samples` counts retained assignments and `copies` includes discarded
ones. `scored` counts eligible clauses with a positive score. `overlap`
and `same_order` compare the two inserted lists for that case. The
matched controls have no such comparison.
The fields from `decisions` through `first_unit_scored` cover the next
1,024 decisions or stop earlier at a simplification or the end of
search. `used` counts distinct clauses that propagated or caused a
conflict, `first_unit` counts those first used for propagation and
`first_unit_scored` counts those among them with a positive score.

December 16, 2026. Solver 13 at `cf3bc15`. Bead `SAT-playground-d96.37`.
