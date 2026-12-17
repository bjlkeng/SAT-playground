# Can small CNF modules tell us which clauses to add?

The [previous study](cnf-module-trails.md#one-resolution-step-on-the-split-multiplier)
found a split multiplier where an implied clause would have prevented a
wrong decision. Can the solver find that clause cheaply without seeing
the future search? Does adding a few such clauses pay for itself?

**Module recovery helped narrow the search for clauses. The ranking
missed the motivating clause.** On two fresh seeds the module search
took a quarter of the CPU time of the same resolution rule on the whole
formula. Its clauses propagated about six times as often. Neither method
answered the split multiplier within the pilot limit.

## A clause the search could use

These clauses occurred together in a small block. A private variable
appears only in that block. Here `h` is private.

```
(¬h ∨ x ∨ z) ∧ (h ∨ ¬y ∨ z)
```

1. At `x = 0, y = 1` the clauses become `(¬h ∨ z) ∧ (h ∨ z)`.
   Neither is unit. The original solver decided `z = 0` and reached
   a conflict before its next decision.
2. Resolution combines the clauses on opposite signs of `h`. The result
   is `x ∨ ¬y ∨ z`. Adding it keeps both parents and forces `z = 1` at
   this assignment. To check the derivation, falsify the three literals.
   The parents then require both `¬h` and `h`.
3. Rank the clauses just before the first decision after 1,000 conflicts.
   This one came **1,089th of 3,200** at seed 0. With a limit of 512 the
   solver missed it. With all 3,200 it propagated `z = 1` after 105
   decisions. The original wrong decision was the 186th. The two searches
   had already diverged, so this cannot establish that the new search
   avoided that particular conflict.

## How the comparison works

1. Use a private copy of Solver 13. Once per run, at the first ordinary
   decision with at least 1,000 conflicts, read the live formula including
   learned clauses. Simplify only by permanent assignments at decision
   level zero. Never treat a decision as a fact in a proof.
2. Compare two ways of choosing parents. The module method recovers
   blocks with two to eight private variables and up to eight other
   variables. It follows the [earlier block algorithm](../tools/module_census.py).
   Each parent must have just one private variable, the one resolved
   away. The unrestricted method accepts any pivot, the variable removed
   by resolution. Both require two three-literal parents and a common
   literal of the same sign. Group parents by that literal and pivot,
   then pair the opposite signs. Keep only consequences with three
   distinct variables. All new consequences of the earlier module rule
   at the first seed 0 checkpoint had this length.
3. Remove duplicate parents, repeated consequences and consequences
   already in the simplified formula. Require two unassigned literals
   for the two initial watches, the literals the solver monitors for
   propagation. This permits insertion without restarting or missing
   a unit clause on the current branch. Prefer a false third literal,
   then an open one, then a true one. Within each group prefer two
   variables near the front of the solver's decision queue. Compare
   the second largest queue timestamp first, then the largest, then
   the smallest. Break ties by internal literal number.
4. Use the same insertion limit of 512 for both methods. Add the clauses
   through the solver's usual learned clause and proof routines. Keep
   both parents. The ordinary solver can still simplify or delete clauses
   later. Also run the default with recording only, and run each method
   through selection with insertion disabled. No run reads an earlier
   trace or list of useful clauses.
5. Follow the new clauses for the next 1,024 decisions. Stop counting
   before any simplification or collection that could move them. Count
   watch visits even when a known true literal saves a clause read.
   Count each assignment or conflict the added clause directly causes.
   Include repeated uses after backtracking. The clause stays in the
   solver after counting ends unless the usual search removes it.
6. Compare at equal total work limits. A tick is the solver's estimate
   of work. Its work counter includes preprocessing, propagation and
   seven ticks per resolution in variable elimination. We also charge
   for generating and inserting the new clauses. The solver can pass a
   limit slightly between checks. Use the first 1,024 decisions to
   compare propagation separately at a common decision count. Changing
   the clauses can change the decisions themselves.

## Which clauses did the ranking find?

After solving, replay the selected clauses on the previous seed 0 trace.
The new generator reproduced exactly the offline module set. Of 3,204
distinct consequences, four were present already. The first 512 in the
full insertion run were exactly the 512 from the bounded run.

| Clauses selected | Distinct clauses that supplied a missed propagation | States with extra propagation | Forced next decision | Opposite choice |
|---|---:|---:|---:|---:|
| First 512 | 6 | 58 | 0 | 0 |
| All 3,200 | 124 | 442 | 9 | 1 |

A uniform sample of 512 would contain 19.84 of the 124 on average
(`512 × 124 / 3,200`). This calculation uses the old trace. Queue
priority did poorly on this example.

In the **live** 512-clause run at seed 0, 171 distinct clauses caused
8,010 assignments in the same number of decisions. The replay asks
whether a clause still forces something after ordinary propagation has
finished. In a live run it can propagate earlier than a parent or another
clause, or help change the decisions. It can also supply the same
assignment after many backtracks. Counting every use as saved work
would overstate the gain.

## Two fresh seeds on the split multiplier

The formula has 52,092 input variables and 312,356 clauses. Each pair
below gives seed 2 / seed 3. The measurement covers the first 1,024
decisions after selection on all six runs. Neither method used the
earlier trace to rank candidates.

| Quantity | Modules | Unrestricted |
|---|---:|---:|
| Distinct new candidates | 3,196 / 3,208 | 243,632 / 243,627 |
| Generation and insertion, CPU milliseconds | 51 / 50 | 206 / 210 |
| Work charged, millions | 10.26 / 10.26 | 23.69 / 23.69 |
| Inserted clauses | 512 / 512 | 512 / 512 |
| Distinct clauses causing propagation or conflict | 122 / 153 | 54 / 104 |
| Visits to their watches | 43,928 / 49,680 | 13,152 / 16,585 |
| Visits requiring a clause read | 11,511 / 10,796 | 3,098 / 2,545 |
| Assignments from these clauses | 6,733 / 7,636 | 1,185 / 1,272 |
| Conflicts from these clauses | 0 / 3 | 0 / 1 |

Module recovery reduced generation time and picked clauses used more
often. The added watches cost work too. In the propagation loop a clause
read, a watch move and a forced assignment each cost one tick. For the
module clauses these three counts sum to 22,948 / 21,444 ticks. For the
unrestricted clauses they sum to 6,041 / 4,786. These direct charges
exclude watch list traversal and the effect on subsequent propagation.
The total propagation work below includes both effects.

| Schedule | Search propagation work over 1,024 decisions, millions | Conflicts over those decisions | Conflicts at 600 million total work |
|---|---:|---:|---:|
| Default | 30.663 / 23.864 | 760 / 694 | 6,562 / 5,132 |
| Detect modules only | 30.663 / 23.864 | 760 / 694 | 6,285 / 4,892 |
| Add using modules | 30.627 / 23.122 | 760 / 686 | 5,009 / 6,423 |
| Detect unrestricted only | 30.663 / 23.864 | 760 / 694 | 5,757 / 4,596 |
| Add unrestricted | 30.654 / 22.629 | 760 / 713 | 5,333 / 4,959 |

The module clauses reduced propagation work by 36,279 / 742,237 ticks
in this window. Neither saving covered the estimated 10.26 million
ticks for generation. The unrestricted clauses also came up short.
The default had already spent about 420 million by insertion.
Detection alone preserved the observed decisions and propagation counts
and produced an exact prefix of the default proof. Charging for the scan
left less work for search. With clauses added the number of conflicts
went in opposite directions across seeds for the module method. A
different conflict count gives no measure of distance to an answer.

## Results on formulas the solver answered

Each run here used seed 2. Entries are total work in millions, including
the experiment. The two multiplier formulas have different encodings.

| 2025 training formula | Limit | Default | Modules | Unrestricted | Checked result in all three runs |
|---|---:|---:|---:|---:|---|
| Related multiplier, gm28sparrc | 1,000 | 833.88 | 894.06 | 815.70 | UNSAT |
| Circuit s38417 | 250 | 172.36 | 177.81 | 173.29 | UNSAT |
| x9 | 125 | 48.410 | 48.538 | 48.422 | SAT |

1. On the related multiplier the module rule needed 7.2% more work
   than the default. The unrestricted rule saved 2.2%. Both added 512
   clauses. The gap persisted even after subtracting generation charges.
   One seed cannot distinguish a reproducible gain from a change in search.
2. On s38417 the solver was at decision level 1,319. Of 43 new module
   candidates only one had two open literals. The unrestricted rule could
   attach 38. Neither set received a watch visit during the 1,024
   decisions, which spanned just one conflict.
3. On x9 neither rule found a clause. Both paid for detection and made
   exactly the default number of decisions and conflicts.

**Stop before a large run of this ranking.** Module recovery is useful
for finding a small pool cheaply. Frequent propagation alone was a poor
selection criterion. The next test I would run is a cheap comparison
against uniform sampling and a ranking based on which pairs of literals
were recently false together. Use only history before insertion. Test on
later decisions and other seeds. A selector should find more otherwise
missed propagations than the uniform sample before spending a large
benchmark budget. The broader experiment remains separate.

The [ranking follow-up](clause-ranking.md) found that the earlier rule
picked more useful clauses than the pair score on each of four fresh
seeds. Of 46 useful clauses picked by the pair rule, 42 had score zero
and were selected by the earlier rule breaking ties.

## Cost and correctness checks

- The charge for generation is a deterministic estimate. It counts
  watch words, clause and literal visits, neighbor checks, group keys,
  seven ticks per pair tested and 20 per insertion. A sort of `n`
  entries costs `floor(n × floor(log2(n + 1)) / 4)` ticks. The weights
  are uncalibrated. In particular, the module scan consumed about 0.05
  CPU seconds in a 33 to 35 second run and was charged about 1.7% of
  the total work limit. The short-window comparison cannot establish
  a wall-time loss. CPU measurements include logging. Proof checking
  runs separately and is outside the search budget.
- The generator stops at 50 million work units or the remaining work
  budget, whichever is smaller. It skips inputs above 400,000 current
  variables or 1.5 million live clauses. It asks the solver for 512 MiB
  of headroom, uses fallible growth for candidate lists, reserves clause
  storage before insertion and respects the solver's stop flag. These
  are pilot limits. No reported training run hit a generation limit.
- The default observer matched the unmodified solver's entire final work
  counter line and all three proof files on the split multiplier at
  seeds 0, 2 and 3. The detector runs without additions also matched
  every recorded window count. On the two fresh seeds peak resident
  memory was about 225 MiB for the default and the module runs and
  230 MiB for unrestricted insertion.
- Each added clause uses the normal proof routine in external variable
  numbers. Compare its actual bytes in the proof with the insertion log.
  Check any preprocessing certificate with VeriPB, a checker for
  pseudo-Boolean proofs, and replay the proof through the last insertion
  with DRAT-trim in forward mode. This checks prior simplifications,
  permanent assignments and additions even when the solver stops without
  an answer. All 6,823 additions across ten training runs passed. Each of
  the six UNSAT answers passed the full proof checker. All three SAT
  models satisfied every input clause.
- The small SAT and UNSAT tests both use an added clause. The first
  parent has a fourth literal fixed false by a unit. Flipping the sign
  of `z` in both the log and the proof makes the checker reject it.
  Other cases cover a consequence already present, a work cutoff and
  a memory limit that makes the generator step aside.

## Reproduction

Use the 2025 training files and local proof checkers. Run from the
repository root. The private build, proofs and logs stay in
`log/d96-36/`. This example uses one core. The pilot used two.

```bash
set -e
ulimit -v 16384000
taskset -pc 35 "$$"
RUSTFLAGS='' cargo build --offline --locked --release -j1 --manifest-path solver/13-kissat-rs/Cargo.toml
resolution_pilot() { python3 tools/short_resolution.py "$@"; }
resolution_pilot build
resolution_pilot selftest
resolution_pilot run 3ec81fc 0 stock plain block all-block
for seed in 2 3; do
    resolution_pilot run 3ec81fc "$seed" stock plain scan-block block scan-global global
done
for formula in a708837 09cd83e 6e13978; do
    resolution_pilot run "$formula" 2 plain block global
done
resolution_pilot report
# Optional comparison after selection. Use the earlier study's seed 0
# snapshot and trail or recreate them with tools/module_trail.py.
resolution_pilot audit log/module-trail-2026-12-16/3ec81fc-0
```

In the [run table](../benchmarks/rl/short_resolution_2026-12-16.tsv),
`plain` records the default. `stock` checks the same settings with the
untouched release binary and has no separate row. The `scan-` prefix
means detection alone. `block` uses modules, `global` is unrestricted
and `all-block` raises the insertion cap to 4,096 for the seed 0
diagnostic. `before` is work at insertion, `us` measures generation and
insertion in CPU microseconds and `proof_bytes` counts the appended proof
steps in bytes. `final_*` and `search_ticks` cover the full run.
`decisions` through `used` cover the observation window. `units`
counts forced assignments, including repeated ones. `used` counts
distinct clauses causing at least one assignment or conflict.

[Driver](../tools/short_resolution.py) and [private solver code](../tools/short_resolution.rs).
December 16, 2026, Solver 13 at `173cab4`, Intel Xeon Gold 6154, CPUs
34 and 35, 16,000 MiB per process on a shared host. Bead
`SAT-playground-d96.36`. The solver and its defaults are unchanged.
The pilot used no holdout data and launched no large benchmark.
