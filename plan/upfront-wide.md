# Do the earlier savings hold across more formulas?

One multiplier supplied 93% of the time saved in the
[first experiment](upfront-clauses.md). Can adding all eligible
three-literal clauses immediately after preprocessing also reduce
work on other formulas?

**Keep upfront insertion off by default.** The control solved one
more case in the primary comparison. Two formulas, including the
earlier multiplier, accounted for more than the net time saved on
shared answers. Insertion gained one model in a separate sample of
eight harder formulas. Both changes in solved count reversed on at
least one later seed.

## What changes on one formula

For a small example, use four clauses from the original input
`544707209399nc`. Write `x` for variable 2081, `y` for 4173, `z`
for 2855 and `h` for 180. Resolution combines two clauses on opposite
signs of one variable and removes that variable.

1. Resolve each row on `h`. Add the last column and keep both parents.

| First parent | Second parent | Added clause |
|---|---|---|
| x ∨ h ∨ ¬z | x ∨ ¬h ∨ ¬y | x ∨ ¬y ∨ ¬z |
| x ∨ h ∨ ¬y | x ∨ ¬h ∨ z | x ∨ ¬y ∨ z |

2. With `y = 1` and `z = 1`, the first added clause forces `x`. With
   `y = 1` and `z = 0`, the second forces `x`. At seed 13 both clauses
   were recorded as reasons for assigning variable 2081 at decision
   count 83. The record counts assignments again after backtracking.
3. With just `y = 1`, the two additions become `x ∨ ¬z` and `x ∨ z`.
   Neither is unit. Resolving them on `z` would give `x ∨ ¬y` and force
   `x` immediately. Here that binary clause can also be derived
   directly by combining the second parent of the first row and the
   first parent of the second row on `h`.

The timed solver adds only the clauses in step 1. We tested step 3
separately on the saved formulas. A propagation is evidence
that a clause was used. It does not tell us whether the remaining
search became shorter.

## Protocol fixed before running

1. Use only the 293 training formulas in the 2025
   [structure table](../benchmarks/rl/structure_2025.tsv). Require at
   most 400,000 input variables, at most 1.5 million input clauses and
   at least one decision by the default solver at seed 0 in the December
   15 run. There are 142 such inputs. Take **all 42** that used less
   than one billion ticks there. A tick is the solver's estimate of
   work. This selects affordable searches on two cores. It also
   selects for formulas where the default solver did well.
2. Use seeds 12 and 13 with 1.5 billion ticks per run. Pair the same
   private executable with and without detection and insertion. Run
   the two versions on the same core. Alternate which runs first and
   reverse that order at the second seed. Measure the same 42 formulas,
   the 41 without gm28sparrc and the 36 absent from the earlier pilot.
3. Separately probe eight harder inputs at seed 12 with 800 million
   ticks per run. In increasing order of previous work, take the first
   seven additional families with over 80% of variables recognized as
   gate outputs, one input per family. Include the previously unresolved
   gm16spctrc. Keep these eight out of the main totals.
4. Freeze the [50 inputs](../benchmarks/rl/upfront_sample_2026-12-17.tsv)
   and both budgets before the first run. Keep the earlier rule for
   [deriving clauses](upfront-clauses.md#which-clauses-qualify).
   Raise the private experiment's limit from 4,096 to 65,536. If the
   complete list exceeds that limit or the remaining work budget,
   insert none. Charge the scan. Reject partial insertion. Keep the
   existing 50 million tick discovery limit and size and memory checks.
5. Compare solved counts first. For work PAR-2, charge twice the limit
   for a run without an answer. Compare time and work to a solution
   only for cases solved by both. Report by family. Count a formula
   and seed as one case. Check every model, refutation and insertion,
   including insertions on runs without an answer. Include discovery,
   insertion and proof writing in solve times. Report validation
   separately. A different benchmark is running on this host, so use
   work limits and treat small timing differences with caution.

The prior work and decision counts in the sample come from
`log/abtest-readers14-2025-2026-12-15-15-13-10/default/results.tsv`.
No holdout inputs or released solver changes.

## Follow-up chosen during the experiment

The first 28 complete pairs included two sat03-nw comparisons that
showed large work reductions on different seeds. Test all three
sat03-nw formulas on four additional seeds, 14 through 17. Use the
primary work limit and alternate the order of the two runs for each
formula. Count these 12 pairs separately. Keep them out of the 42
formula comparison even if the effect disappears.

The eight harder inputs produced one new model on jkkk at seed 12.
Repeat that formula alone at seeds 14 through 17, with the original
800 million tick budget. This covers both inputs whose answer counts
changed in the initial experiment. Keep the four additional pairs on
jkkk separate from every other total.

## Answers, work and time

**The control solved 80 of 84 cases. Upfront insertion solved 79.**
There was one lost model, no new answer and no contradiction. Four
cases reached the work limit in both versions. Among the 79 common
answers, insertion used less work in 12 and more in 67.

Each row gives the control first, then insertion. A pair is one
formula at one seed. CPU and elapsed seconds and the work change
cover only common answers. Work PAR-2 includes every pair. It counts
twice the work limit for a run without an answer. Lower is better.

| Formulas | Pairs | Solved | Both | CPU seconds | Elapsed seconds | Work change | Work PAR-2 change |
|---|---:|---:|---:|---:|---:|---:|---:|
| All 42 | 84 | 80 / 79 | 79 | 837.37 / 762.52 | 848.42 / 771.66 | −5.38% | +0.75% |
| Without gm28sparrc | 82 | 78 / 77 | 77 | 750.45 / 715.83 | 761.07 / 724.71 | −4.10% | +1.89% |
| 36 absent from the pilot | 72 | 68 / 67 | 67 | 664.69 / 623.58 | 673.69 / 631.66 | −5.11% | +1.55% |
| Of those 36, excluding sat03-nw | 66 | 62 / 62 | 62 | 544.97 / 547.84 | 553.17 / 555.50 | +1.72% | +1.13% |

The last row is an exploratory comparison chosen after observing
the results. The first three were specified in advance.

### What accounts for the change?

1. **One lost answer outweighed the reduction on shared answers.**
   The shared answers used 32.664 billion ticks for the control and
   30.908 billion for insertion. At seed 12 the control found a model
   on `544707209399nw` in 902 million ticks. Insertion ran out at
   1,500 million. At a penalty of 3,000 million the difference for
   that case is 2,098 million ticks. The four other unfinished pairs
   cancel. The full totals are 45.567 and 45.908 billion ticks.
2. **Two formulas saved more time than the entire net saving.**
   On the 79 shared answers CPU time fell 8.94%. Of the 74.85 seconds
   saved, 40.23 came from gm28sparrc and 47.01 from `2013113162201nw`.
   The remaining 75 common answers cost 12.39 seconds more combined.
   Across the 36 new formulas the time saving disappears when we
   exclude the three sat03-nw inputs.
3. **The original multiplier effect repeated.** On gm28sparrc all
   3,849 additions were present from the first decision. On each seed
   they forced 43,510 assignments in the first 1,024 decisions and
   search propagation in that window fell from 199.19 to 17.74 million
   ticks. Over the full solve, seed 12 took 44.70 versus 15.88 CPU
   seconds and seed 13 took 42.22 versus 30.81. On seed 13 both runs
   had 2,709 conflicts. Insertion made 71,172 decisions versus 4,364
   and propagated 70.6 million literals versus 104.3 million. The
   control needed more propagation for the same number of conflicts.
   Including [the earlier runs](upfront-clauses.md), insertion saved
   work on six of six seeds for this one formula.
4. **Other effects changed with the seed.** At seed 13 the 108 clauses
   in the worked example lowered work by 54%. At seed 12 the same
   formula took 107% more work. The early assignments alone were
   poor predictors. The pilot's gain on intel047 also disappeared.
   With 45 clauses the work rose 0.2% and 31.3% on the two new seeds.
   The smaller multiplier gm16sparrc again took 7.6% more work on both.
5. **Only 19 of the 42 formulas received clauses.** Of the 38 runs
   with additions, 12 used at least one for propagation or a conflict
   in the initial observation window. The window lasts 1,024 decisions
   or ends sooner at a simplification or the end of search. The solver
   may use them later. Among the 37 common answers with additions,
   work fell in 12 and rose in 25. The other 42 common answers had no
   additions and paid only for the scan.

### How much did the scan charge matter?

Discovery and insertion took 1.48 CPU seconds in total and were
charged 401.0 million ticks over all 84 runs. On 22 formulas the
scan finished without finding any new clause. On one more, a
32-input circuit, it reached the discovery limit on both seeds
without inserting anything. At seed 12 scanning took 0.13 CPU seconds
and cost 50 million ticks, 7.3% of the control's work. No list reached
the original 4,096 clause limit on the 42 formulas. The most was 3,849.

As a sensitivity check, subtract only the charge on runs that
finished and leave every penalty unchanged. The difference in work
PAR-2 shifts from +0.75% to −0.10% overall, and from +1.55% to +0.74%
on the 36 new formulas. This calculation treats the scan as free
and keeps all actual answers fixed. The charge is an estimate and
has not been calibrated against the solver's other work counters.
The lost answer was on an input where the scan cost just 0.58 million
ticks. Neither calculation supports enabling the rule by default.

### Primary results by family

Each row lists the control first, then insertion. A dash means no shared answer. Changes smaller than 0.05%
round to zero. The two seeds on each formula can repeat the same
initial search.

| Family | Pairs | With additions | Solved | Both | CPU seconds | Work change | Work PAR-2 change |
|---|---:|---:|---:|---:|---:|---:|---:|
| anon-id | 2 | 0 | 0/0 | 0 | — | — | +0.0% |
| aprove | 2 | 2 | 2/2 | 2 | 4.36 / 4.57 | +1.6% | +1.6% |
| arith-xor-misc | 2 | 0 | 2/2 | 2 | 16.33 / 16.24 | +0.3% | +0.3% |
| battleship | 2 | 0 | 2/2 | 2 | 2.26 / 2.25 | +0.1% | +0.1% |
| bits-fast | 4 | 2 | 4/4 | 4 | 12.89 / 13.02 | +1.3% | +1.3% |
| break-scheduling | 2 | 0 | 2/2 | 2 | 32.93 / 32.88 | +0.1% | +0.1% |
| circuit-gates | 4 | 0 | 4/4 | 4 | 39.91 / 40.16 | +4.8% | +4.8% |
| clique-coloring | 2 | 0 | 2/2 | 2 | 2.55 / 2.55 | +0.0% | +0.0% |
| gm-sparrc | 4 | 4 | 4/4 | 4 | 91.12 / 51.09 | −25.5% | −25.5% |
| hwmc-step-transition | 4 | 4 | 4/4 | 4 | 39.95 / 39.97 | +1.3% | +1.3% |
| hwmcc-iter | 4 | 4 | 4/4 | 4 | 85.43 / 92.20 | +7.7% | +7.7% |
| iscas | 6 | 6 | 6/6 | 6 | 35.41 / 35.64 | +0.3% | +0.3% |
| itc2021 | 4 | 0 | 4/4 | 4 | 57.82 / 57.75 | +0.6% | +0.6% |
| itc99 | 10 | 10 | 10/10 | 10 | 176.73 / 179.50 | +1.9% | +1.9% |
| ktf | 2 | 0 | 0/0 | 0 | — | — | +0.0% |
| mp1 | 2 | 0 | 2/2 | 2 | 28.69 / 28.43 | +0.5% | +0.5% |
| ramsey | 8 | 0 | 8/8 | 8 | 4.81 / 4.86 | +7.4% | +7.4% |
| regrandom | 4 | 0 | 4/4 | 4 | 50.30 / 49.36 | +2.1% | +2.1% |
| sat03-nw | 6 | 6 | 6/5 | 5 | 119.72 / 75.74 | −35.9% | +4.0% |
| scpc | 2 | 0 | 2/2 | 2 | 23.20 / 23.35 | +0.2% | +0.2% |
| x9 | 4 | 0 | 4/4 | 4 | 3.64 / 3.58 | +0.0% | +0.0% |
| xor-op | 4 | 0 | 4/4 | 4 | 9.32 / 9.38 | +0.5% | +0.5% |

## Eight harder formulas

The control answered none. Adding six clauses gave one checked model
on jkkk at 507 million ticks. Both versions reached the 800 million
limit on the other seven inputs. There are no common answers on which
to compare time to a solution.

| Family | Added | Assignments forced early | Control | Insertion |
|---|---:|---:|---|---|
| jkkk | 6 | 3 | Limit | SAT |
| singletons | 0 | 0 | Limit | Limit |
| case | 0 | 0 | Limit | Limit |
| parity | 19 | 896 | Limit | Limit |
| hwmcc-bob | 2 | 0 | Limit | Limit |
| grs | 2 | 0 | Limit | Limit |
| bp | 10 | 1 | Limit | Limit |
| gm-sparrc | 3,286 | 23,931 | Limit | Limit |

The unresolved split multiplier gm16spctrc had many direct uses,
as in the pilot. The added clauses reduced propagation work in the
first 1,024 decisions from 17.50 to 10.96 million ticks. The scan
and insertion cost 10.05 million ticks. That charge alone exceeds
the initial saving. On the other hand, only two of the six additions
on jkkk propagated or caused a conflict in that window. A count of
early assignments alone would have ranked the unresolved multiplier
ahead of the only newly solved formula.

## Do the gains and losses repeat on fresh seeds?

The three sat03-nw inputs produced 11 models with insertion and
8 without it on seeds 14 to 17. On the eight shared answers CPU time
rose from 122.87 to 154.22 seconds, up 25.5%. Counting unfinished
runs, work PAR-2 fell 31.7%. The three extra models determined the
direction of the result, just as one lost model did in the primary
comparison.

Each row covers four new seeds of the same formula. The control
comes first. CPU time covers only shared answers. The last row uses
the lower work limit for the harder formulas.

| Input | Solved | Both | CPU seconds | Work change | Work PAR-2 change |
|---|---:|---:|---:|---:|---:|
| 2013113162201nw | 2 / 4 | 2 | 34.98 / 46.40 | +30.2% | −60.2% |
| 544707209399nw | 2 / 3 | 2 | 29.89 / 47.73 | +52.0% | −15.5% |
| 544707209399nc | 4 / 4 | 4 | 58.00 / 60.09 | +6.6% | +6.6% |
| jkkk | 1 / 0 | 0 | — | — | +21.0% |

1. On `2013113162201nw`, insertion gained models at seeds 16 and 17.
   It saved 16% of the work at seed 14 and more than doubled the work
   at seed 15. Of the three related formulas, this one accounts for
   the entire net gain in solved count across the six seeds.
2. On `544707209399nw`, insertion lost a model at seed 12 and gained
   one at seed 14. Both versions solved four of six seeds.
3. On `544707209399nc`, the worked example, the same 108 additions
   forced five early assignments and caused one early conflict on each
   new seed. Work fell 43% and 71% on seeds 14 and 16 and rose 73%
   and 58% on seeds 15 and 17. Seeing a clause propagate early did
   not predict whether it would save work overall.
4. On jkkk the control alone found a model at seed 16 in 489 million
   ticks. Neither version solved the other three new seeds. Including
   the first run, each version found one model in five attempts.

These were selected after looking at the first runs. More seeds
measure how often the effect repeats on those same inputs. They
give no estimate of how often a new input benefits.

## Can the solver derive a stronger clause?

This question came from looking at the two real propagations in the
worked example. The [offline analysis](../tools/upfront_binaries.py)
uses only the saved runs. It does not measure time saved by a new
solver option.

1. For each primary formula at seed 12, find all pairs of added
   clauses `a ∨ b ∨ c` and `a ∨ b ∨ ¬c`. Count the distinct clauses
   `a ∨ b` they imply, once per formula. These two parents together
   are equivalent to their binary clause.
2. Reconstruct the formula at insertion from the input, the initial
   derived clauses and the additions and deletions in the checked
   proof up to that point. Propagate the root units. Count which
   binary clauses are present and which have a complementary pair of
   three-literal parents already in that formula.
3. From the root, set `a` false and check for `b` or a conflict.
   Undo that assignment and test the other direction. Repeat with
   the experimental additions. A missing direction means propagation
   alone left the other literal open. Test the validity of each
   candidate separately by falsifying **both** literals and requiring
   a conflict after adding the parents.

The [binary clause counts](../benchmarks/rl/upfront_binaries_2026-12-17.tsv)
cover every primary formula with at least one such pair.

| Input | Added | Binaries | Direct after preprocessing | Missing directions after insertion |
|---|---:|---:|---:|---:|
| Wallace_Bits_Fast_8 | 235 | 116 | 58 | 230 / 232 |
| 2013113162201nw | 114 | 56 | 28 | 112 / 112 |
| 6s299b685_Iter22 | 544 | 3 | 0 | 6 / 6 |
| 544707209399nw | 100 | 50 | 25 | 100 / 100 |
| 544707209399nc | 108 | 54 | 27 | 108 / 108 |

For the three sat03-nw formulas, all 320 directions were missing
both before and after the additions. The 160 candidate binary clauses
were absent. Exactly 80 already have a direct derivation from two
three-literal clauses after preprocessing. The other 80 lacked such a
direct derivation in the reconstructed formula. This is a concrete
reason to test the direct binary rule separately. With just one boundary
literal set, it can propagate where the three-literal additions
cannot. Whether this happens often enough on actual searches to
justify another scan remains open.

The reconstruction checks unit propagation in the clauses recorded
in the proof. It does not simulate specialized engines, later
simplification or the order in which watches are visited. In the
table, `checkable` counts conflicts on falsifying both literals before
insertion. `subsumed` counts additions that contain a candidate binary
clause, so a single binary could replace that longer clause. Several
binaries can cover the same addition.

## Decision after the wider test

Stop the single-pass resolution experiments here. In the main
comparison the solver found one fewer answer, and two inputs
accounted for more than the net CPU time saved on common answers.
Keep the solver defaults unchanged.

The binary clause experiment is shelved too. The example above
shows how a binary clause can force `x` with `z` still open. We measured
that difference in propagation on saved formulas. We did not time
insertion of either the directly derived binaries or the ones derived
through intermediate clauses.

## Validation cost

During the run, one REGRandom proof took over five minutes to check
after 17 seconds to produce. To avoid spending the same work twice,
if the first check in a pair takes at least 120 seconds, allow the
second refutation to use that check only if it matches the verified
proof on the same formula and seed. Compare SHA-256 digests for the
proof, preprocessing certificate and derived CNF, including which
files are present. Recheck each such match when making the table.
Keep independent checks of all additions. This changes only the
checks after a solver exits. It leaves both solver runs and their
measured work and time unchanged.

The first such proof took 1,068 seconds to check, close to the initial
1,200 second safety limit. Allow the usual 3,600 seconds for checks
on reruns and for the remaining seed of this formula. This limit
applies only to validation. The solver has the same work budget.

Of the 184 runs making up the initial 92 pairs, 60 produced models,
100 produced refutations and 24 reached their limits. The main
sample had 14,558 verified insertions. The harder sample had 3,325.
In the primary experiment, checks took 1,809 elapsed seconds for the
control and 2,347 for insertion. The two REGRandom inputs accounted
for 3,206 of these 4,156 seconds across both versions. All four pairs
had identical proofs. The check of the first took 547 to 1,068
seconds per pair. The other proof in each pair matched the verified
files. This cost is separate from solver CPU and elapsed time.

The additional seeds contributed 32 runs and 1,312 verified
insertions. Across all 216 measured runs there were 80 checked models,
100 checked refutations and 36 unfinished searches. All 19,195
insertions checked, including those in unfinished runs. There were
no contradictory answers. Validation across all three samples took
1,810 elapsed seconds for the control and 2,596 for insertion, summed
across the runs.

In 48 initial pairs the scan added nothing. For the 42 with answers,
the search counters and proofs matched after subtracting the scan
charge. The six unfinished pairs matched six additional control runs
given the same remaining work for search. All six reached their work
limits. They are excluded from the performance tables.

The private build passed 202 Rust unit tests, the 15 original toy
cases and a new test with 4,097 independent modules. At a limit of
4,096 it inserted nothing. At 65,536 all 4,097 additions checked.
Tests also detect changed or missing proof files, invalid proof steps
and an incomplete binary proof. All nine solver smoke tests passed.

## Reproduction and interpretation

Use the 2025 inputs, proof checkers and solver sources at `b97cb9c`
with the tools in this change. The [driver](../tools/upfront_wide.py)
builds a private copy in the log directory. The released solver and
its defaults are unchanged. Run the following from the repository
root. Each worker and all its checks inherit a single CPU and a
16,000 MiB address space limit. The jobs ran on CPUs 34 and 35 of
the shared Xeon Gold 6154 machine.

```bash
set -e
ulimit -v 16384000
export CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
taskset -c 34 python3 tools/upfront_wide.py build
taskset -c 34 cargo test --offline --locked --manifest-path log/upfront-wide-2026-12-17/private/Cargo.toml --bin sat-solver
taskset -c 34 python3 tools/upfront_wide.py selftest
taskset -c 35 bash tools/smoke_test.sh solver/13-kissat-rs
taskset -c 34 python3 tools/upfront_wide.py run 0 &
worker=$!
taskset -c 35 python3 tools/upfront_wide.py run 1
wait "$worker"
taskset -c 34 python3 tools/upfront_wide.py report --match
taskset -c 34 python3 tools/upfront_wide.py followup
taskset -c 34 python3 tools/upfront_wide.py report --followup sat03-nw --match
taskset -c 34 python3 tools/upfront_wide.py followup --family jkkk
taskset -c 34 python3 tools/upfront_wide.py report --followup jkkk --match
taskset -c 34 python3 tools/upfront_binaries.py --selftest
taskset -c 34 python3 tools/upfront_binaries.py
```

The additional seed runs can use either core once free. Each
pair stays on one core. The driver resumes completed runs in
`log/upfront-wide-2026-12-17/` and rejects mixed executables.
Use an empty log directory for a new experiment. The
[run table](../benchmarks/rl/upfront_wide_2026-12-17.tsv) and
additional seeds on [sat03-nw](../benchmarks/rl/upfront_repeats_2026-12-17.tsv)
and [jkkk](../benchmarks/rl/upfront_jkkk_2026-12-17.tsv)
use the [pilot columns](upfront-clauses.md#reproduction). Here
`plain` is the control and `block` tries all eligible additions.
`verified_by` names the other run if its checked proof matched.
`generation` counts work charged for scanning and insertion, and
`us` measures CPU microseconds spent on both. An answer of `UNKNOWN`
means the run reached its work limit. A status of `budget` refers
only to discovery. Search can continue after a refused scan.

For a run that added nothing and exhausted its budget, `--match`
uses an extra control with the scan charge subtracted from its limit.
That allows exactly the same work for search. These checks never
replace the controls at the original limit in the tables.

December 17, 2026. SAT-playground-d96.43. Binary follow-up shelved in SAT-playground-d96.44.
