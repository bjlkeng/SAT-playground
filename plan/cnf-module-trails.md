# Do small CNF blocks force literals during real search?

The [first study](cnf-modules.md) found assignments on which a block of
clauses implied more than unit propagation found. Does the solver visit
these assignments? Would it have made a different decision?

**Test earlier binary probing first.** On a bit-vector circuit, binary
clauses alone proved over 600 missed units at each of two seeds. On a
split multiplier, a single resolution step recovered nearly all the
opportunities from short clauses. Both results suggest cheaper experiments
before building a new search mode. This study measured opportunities.
It made no change to the solver or its defaults.

## A decision the multiplier actually made

Take these two clauses from a block in the simplified formula. Only the
block uses the variable `h`.

```
(¬h ∨ x ∨ z) ∧ (h ∨ ¬y ∨ z)
```

1. The solver reached `x = 0, y = 1`. The clauses became
   `(¬h ∨ z) ∧ (h ∨ z)`. Neither was unit.
2. With `h = 0` the second clause forces `z`. With `h = 1` the first
   forces it. Resolution, combining clauses on opposite literals, gives
   `x ∨ ¬y ∨ z`. This clause is unit at the same assignment.
3. The solver decided `z = 0`. A conflict followed before its next
   decision. With the extra clause present at that assignment, propagation
   would have set `z = 1`. The conflict could also have taught the solver
   something useful, so preventing it has no fixed value in running time.

This was the 186th sampled decision of the first window at seed 0. The
conflict counter went from 1,045 to 1,046. The internal variable numbers
for `x, y, z, h` were 2544, 47914, 47900 and 47913. The clauses are
276891 and 276899, counting from zero in that snapshot. These numbers
are specific to this point in search.

## How the measurement works

1. Select the five formulas with over 300,000 input clauses and recovered
   blocks in the earlier study. Add a 2.26 million clause Sudoku. All six
   were unanswered at 1,800 seconds in the December 14 default run on the
   2025 training set. Use seed 0 on all six. Repeat the split multiplier
   and bit-vector circuit at seed 1 after seeing the initial results.
2. In a private build, record the first 1,024 ordinary decisions starting
   at or after each of 1,000 and 10,000 conflicts. A sample is the partial
   assignment **before** a decision, once propagation has stopped. Save
   the chosen literal separately. At the first sample of each window,
   take all live clauses, including learned clauses, and simplify by the
   assignments fixed at the root. Use current internal variable numbers.
   End the window before any database reduction, probing or elimination.
   All 16 windows reached 1,024 samples. Later learned clauses still take
   part in ordinary propagation. The block finder sees the first snapshot.
3. Reuse the first study's block finder. A block contains every clause
   mentioning any of two to eight private variables. It has at most eight
   other variables, its boundary. Project out the private variables by
   retaining exactly those boundary assignments that extend to a model
   of the block. Compute every prime implicate, an implied clause from
   which no literal can be removed. A clause of length at most three is
   called short here. The test uses only boundary assignments, even if the
   search has assigned some private variables.
4. At each sample check that every saved clause is satisfied or has at
   least two open literals. For each length limit, test the projected
   clauses against that same assignment. Count a conflict if a clause is
   false, and separately if two clauses force opposite values. Otherwise
   count each forced literal once. No new assignments feed back into the
   search or the other blocks. At length eight the test covers all single
   block consequences on the boundary. It does not combine several
   blocks to derive further implications.
5. Run the unmodified solver on the same inputs with the same 12,000
   conflict limit. Compare the reported work, decisions, conflicts, final
   clause statistics and file hashes for the proof and its two companion
   files. The runs stopped without an answer. Matching proof prefixes
   check the recording method. They do not certify an answer or any
   proposed insertion into the running solver.

## What the search visited

Short clauses could propagate in 9,094 of 16,384 sampled states. They
fixed the next decision variable just 38 times. The solver chose the
opposite value once. Across all 16 snapshots, 1,866 distinct short
clauses applied, counting each snapshot separately. Of these, 1,816
passed the direct local proof check, 44 needed one split and six needed
more. There were 1,710,044 short candidates before removing duplicates.

Each row covers 2,048 decisions. “Extra” counts states with at least one
additional forced literal and no detected conflict. “Next” counts the
subset where the next decision variable was forced. “Opposite” is the
subset of Next where the solver chose the other value. “Conflict” counts
states where the block already failed. The first four result columns use
clauses of up to three literals. The last column allows up to eight.

| Training formula | Input clauses | Seed | Extra | Next | Opposite | Conflict | Extra up to 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Split multiplier | 312,356 | 0 | 779 | 29 | 1 | 0 | 959 |
| Split multiplier | 312,356 | 1 | 790 | 3 | 0 | 0 | 862 |
| School timetable | 829,219 | 0 | 1 | 0 | 0 | 0 | 1 |
| Hypotenuse circuit | 885,166 | 0 | 2,030 | 3 | 0 | 0 | 2,031 |
| Bit-vector circuit | 1,258,524 | 0 | 2,045 | 2 | 0 | 0 | 2,045 |
| Bit-vector circuit | 1,258,524 | 1 | 2,039 | 1 | 0 | 4 | 2,039 |
| Pyramid | 686,090 | 0 | 1,402 | 0 | 0 | 0 | 1,755 |
| Sudoku | 2,262,848 | 0 | 8 | 0 | 0 | 0 | 1,024 |

Allowing clauses of up to eight literals raised Extra to 10,716, Next
to 74 and Opposite to six. Most of the change on Sudoku came at length
four. At the later checkpoint, those clauses gave an extra propagation
at all 1,024 decisions and never fixed the next decision variable.
One five-literal clause did fix it once, opposite to the chosen value.
The first window contained no new conflict and no extra propagation.

A high Extra count can come from one persistent implication. For example,
on the hypotenuse circuit three binary clauses supplied a missed literal
at 699 of the first 1,024 decisions. Counting each new run of consecutive
decisions forcing the same literal gave just nine starts. On the bit-vector
circuit the four conflict states at seed 1 were consecutive. One clause,
`¬209897 ∨ 296226 ∨ ¬296235`, accounted for all four. A case split on
one variable sufficed to prove it by propagation on both branches.

The samples are correlated and cover very different amounts of search.
The timetable's first window went from 1,000 to 1,001 conflicts. The
multiplier's went from 1,002 to 1,689 at seed 0. The totals describe
these windows only. The repeat seeds were selected for follow-up. There
is no estimate here of a population success rate, saved conflicts or time.
Earlier propagation could also affect later decisions on other variables.

## Two cheaper tests

### Binary probing on the bit-vector circuit

A unit clause from a projection can be useful even when the solver never
decides on its variable. For example, a block contained these four binary
clauses, using the snapshot's variable numbers.

```
(242 ∨ 244) ∧ (¬242 ∨ 361) ∧ (244 ∨ ¬361) ∧ (¬244 ∨ 341)
```

1. Temporarily set 341 false. Propagation sets 244 false, then 242 true,
   then 361 true. The third clause fails. Therefore 341 is true at the
   root. This is failed literal probing, trying a literal to expose a
   conflict.
2. For each observed projected unit, try its negation in isolation using
   only binary clauses in the snapshot. Repeat on the full snapshot.
   Then set all units that passed the full check together and propagate
   at the root. The last count includes the tested units.

| Seed at 1,000 conflicts | Distinct units observed | Open at all 1,024 decisions | Proved by binaries | Total assignments at root |
|---|---:|---:|---:|---:|
| 0 | 622 | 610 | 622 | 3,357 |
| 1 | 618 | 602 | 618 | 3,337 |

At 10,000 conflicts the block finder gave zero projected unit clauses
on this circuit at both seeds. A later snapshot can change the blocks
or eliminate variables. It cannot tell us which of the earlier units the
solver learned. Solver 13 [already probes binary clauses](../solver/13-kissat-rs/src/backbone.rs)
during [preprocessing and search](../solver/13-kissat-rs/src/probe.rs).
First track the lifetime of the earlier variables across substitutions.
Test an earlier second call or a small increase in the effort limit.
Stop if ordinary simplification catches up at lower cost.

The [binary probing follow-up](early-binary-probing.md) tracked all 622
and 618 literals to permanent assignments by 9,337 conflicts. Earlier
probing fixed more at the first round during search on fresh seeds, with
mixed effects on the work to 10,000 conflicts.

### One resolution step on the split multiplier

Use the pattern from the first example. Select two three-literal clauses
with one private variable in opposite polarities and a shared boundary
literal of the same sign. Resolve on the private variable. Drop tautologies
and duplicates within each block. This needs neither a truth table nor a
binary decision diagram. We chose the rule after examining the first
wrong branch, so the comparison is exploratory.

| Seed | Method | Candidates across both snapshots | Distinct clauses that applied, summed per snapshot | Extra | Next | Opposite |
|---|---|---:|---:|---:|---:|---:|
| 0 | All short prime implicates | 17,087 | 153 | 779 | 29 | 1 |
| 0 | One resolution step | 6,150 | 149 | 777 | 29 | 1 |
| 1 | All short prime implicates | 17,062 | 118 | 790 | 3 | 0 |
| 1 | One resolution step | 6,179 | 114 | 760 | 3 | 0 |

This one step covered 1,537 of 1,569 states and all 32 forced next
decisions. At seed 1 no short clause applied in the second window.
The rule still proposed 2,975 clauses there. Adding every candidate
would put two watched literals per clause into the lists that propagation
scans. The small fraction used makes that overhead a serious concern.
Compare a bounded selection with the same rule without block extraction.
Keep the original clauses and verify any additions in the running proof.
Then compare ordinary search, detection alone and detection plus clauses
under equal work limits on fresh seeds. Keep a separate abstraction mode
and wider decision diagrams as lower priorities.

The [short resolution pilot](short-resolution.md) has now checked the
insertions in live search. Queue priority ranked the motivating clause
1,089th, below the limit of 512. Modules cut generation time. Neither
method answered the split multiplier in the pilot.

## Checks and reproduction

All eight pairs matched, including the complete work counter lines.
The largest formula also exposed a cost in the offline block finder.
The later snapshot had a clause of 33,608 literals. A block can contain
at most 16 distinct variables. The finder now stops scanning a clause
as soon as it sees the 17th distinct variable at this limit. Previously
it read the entire clause once for every variable in it. The two scans
returned the same blocks on 500 generated formulas with long clauses
and repeated literals.

The [observations](../benchmarks/rl/module_trail_2026-12-16.tsv) give
one row per window and method. The [paired runs](../benchmarks/rl/module_controls_2026-12-16.tsv)
give the identical results and SHA-256 hashes from each pair.

- `held` counts snapshot clauses after root simplification. `nontrivial`
  counts blocks excluding at least one boundary assignment. `width`
  is a cumulative limit on clause length. `candidates` counts clauses
  per block. `fired` counts distinct clauses across blocks that applied
  at least once in that window. Selection by observed use would require
  knowing future decisions.
- On the first block supplying each such clause, `direct` means that
  assuming every literal false led to a conflict by propagation. This
  check is called reverse unit propagation. `split` needed one extra case
  split. `more` passed the truth table check but neither cheap check.
  These local checks omit the cost of generating and verifying full
  proofs in the original variable numbering.
- `conflict` counts falsified clause states and `opposed` counts additional
  states forcing both signs. `conflict_starts` counts runs of consecutive
  falsified clause states. `force` is Extra. `pairs` counts distinct
  literal and decision pairs. `starts` counts consecutive runs separately
  per literal. Next sums `agree` and `disagree`.
- On unit rows, `always` counts observed units that remained open,
  `binary` and `whole` count successful independent checks, and
  `propagated` includes the units themselves. The `resolve` rows use
  the separate rule on three-literal parents.

Run from the repository root with the normal release build available.
The recording tool compiles a separate copy in the local log directory.
It uses a fixed list of 2025 training inputs. The 2026 holdout was
untouched. The two seeds can be run sequentially.

```sh
ulimit -v 16384000
taskset -c 35 python3 tools/module_trail.py selftest
taskset -c 35 python3 tools/module_trail.py build
taskset -c 35 python3 tools/module_trail.py record 0
taskset -c 35 python3 tools/module_trail.py analyse 0
taskset -c 34 python3 tools/module_trail.py record 1 3ec81fc 65f7145
taskset -c 34 python3 tools/module_trail.py analyse 1 3ec81fc 65f7145
```

December 16, 2026. Intel Xeon Gold 6154, CPUs 34 and 35 only, 16,000 MiB
address space per process. The machine was shared with another benchmark.
Logs in `log/module-trail-2026-12-16/`. The private observer is
[`tools/module_trace.rs`](../tools/module_trace.rs). The driver and tests
are in [`tools/module_trail.py`](../tools/module_trail.py).
Beads `SAT-playground-d96.35` through `.40`.
