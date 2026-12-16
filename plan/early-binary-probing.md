# Does earlier binary probing pay on the bit-vector circuit?

The [search study](cnf-module-trails.md) found over 600 forced literals
after 1,000 conflicts and none at 10,000. Did the solver actually learn
their values? Could it do so earlier and save work?

**Keep the default schedule.** In both original runs every one of those
literals was permanently assigned by 9,337 conflicts. On two fresh seeds,
an extra pass and a 25% larger budget each fixed more by 5,000 conflicts.
Neither consistently reduced the work to 10,000 conflicts. No variant
answered the circuit within the pilot budget. I would stop here before
a large run.

## One literal the first pass skipped

Binary probing tries a literal and propagates only clauses of length two.
If the trial fails, the solver can prove a unit clause. Consider these
four clauses from the circuit just before that pass.

```
(a ∨ b) ∧ (¬a ∨ c) ∧ (b ∨ ¬c) ∧ (¬b ∨ d)
```

1. Try `¬d` alone. The last clause forces `¬b`. The first forces `a`,
   the second forces `c`, and the third fails. Hence `d` must be true.
2. Instead try `a` first. Propagation gives `c`, then `b`, then `d`.
   There is no conflict. The solver retains all four temporary values
   while trying further literals. It skips both signs of `d` when its
   turn comes. At the end of the round it undoes the temporary assignments.
3. On this circuit `a, b, c, d` are input variables `243, 251, 257, 252`.
   Trial 98 set `243` true and produced exactly this implication. Trying
   negative signs first also assigned `252` temporarily, from trial 105
   on `¬115`. Neither run proved the unit in preprocessing.

## What we measured

1. Reproduce the two original runs on the 2025 training circuit with
   314,295 variables and 1,258,524 clauses. At the first decision at or
   after 1,000 conflicts, find blocks with two to eight private variables
   and at most eight other variables. Enumerate which assignments to the
   latter extend to each block. Keep the literals true in every extension.
   Prove each one by trying its negation with binary clauses alone.
2. In a private build, record permanent assignments at decision level zero,
   substitutions by equal or negated variables, and eliminations. Use the
   original variable numbers so that renumbering has no effect. For
   example, if `x = ¬y` and then `y = 0`, count `x = 1` once both facts
   are known. Count elimination without such a witness separately.
3. Freeze the intersection of the two lists, 614 signed literals. Use
   seeds 2 and 3 for comparisons. The solver never receives the list.
   Try a second call after the initial sweep and before factoring, and
   separately raise every binary probing budget by 25%. Two additional
   diagnostics reverse the order of the signs only on the first call, or
   quadruple the budget on the circuit. The latter tests whether finding
   all 614 early is sufficient. Neither diagnostic was selected in advance.
4. Give every variant the same work limit per formula, including
   preprocessing. A tick is the solver's estimate of an operation's cost.
   The work counter adds seven ticks per resolution in variable elimination.
   It can pass the limit slightly between checks. Work is deterministic
   here. Wall time on the shared machine and time spent recording the
   measurements are outside this comparison.
5. Compare the default recording with the unmodified solver. The original
   seeds matched the earlier work, conflict counts and three proof file
   hashes per seed. On the fresh seeds every final work counter and all
   three files matched. Check each SAT model against every input clause
   and each UNSAT proof with the project's proof checker.
6. Replay the first call independently. Use the unmodified solver to
   export the clauses after substitution, stopping before the later sweep
   and factoring. The exports with the first binary pass disabled at seed 2
   and enabled at seed 3 were byte identical. Both stopped with zero
   decisions. Check every recorded trial in order against the 234,553
   binary clauses. Each trial was still open and propagated without a
   conflict. The two seeds gave identical trial lists for each order.

## Why another call found nothing before search

All 614 literals already had proofs from those binary clauses. On the
original input, trying each negation separately with full unit propagation
also failed. Setting the 614 together there produced **3,318 additional
root assignments**, including the 614. This is an offline check with a
known list. A solver still has to discover which literals to try.

| First sign | Trials | Targets tried directly, either sign | Temporarily implied | Still open beyond last trial | Permanently fixed |
|---|---:|---:|---:|---:|---:|
| Positive | 59,898 | 0 | 282 | 332 | 0 |
| Negative | 73,260 | 0 | 286 | 328 | 0 |

The 282 include `d` in the example. Every temporarily implied target
received its value before its own position in the candidate list.
Every remaining open target came after the final trial. The second call
raised the total number of preprocessing trials to 127,171. Quadrupling
the budget gave 249,698. Neither fixed even one of the 614 before the
first decision or by 1,000 conflicts. The pass prioritizes remaining
candidates on later calls, so an extra call can still change later results.

## When the default caught up

On the original seeds every tracked literal was actually fixed. None
disappeared by elimination or substitution. The second column counts
distinct literals at the first checkpoint. The last three columns give
new assignments in each interval.

| Seed | Tracked | At 3,033 conflicts | In search between rounds | At 9,336 or 9,337 |
|---|---:|---:|---:|---:|
| 0 | 622 | 378 | 8 | 236 |
| 1 | 618 | 382 | 0 | 236 |

Binary probing fixed 370 in the first round at each seed. Transitive
reduction, which removes redundant binary implications, fixed the other
8 and 12. These counts include propagation triggered by each step.

## Fresh seeds at equal work

Each pair is seed 2 / seed 3. Counts are out of 614. The two intermediate
work checkpoints were chosen after seeing the runs. The limit was 850
million work units. The default had used 671.916 million by the first
decision. All ten runs reached the limit without an answer.

| Schedule | Extra work before search | Fixed by 685 million | By 720 million | By 850 million | Conflicts at limit |
|---|---:|---:|---:|---:|---:|
| Default | 0 | 382 / 382 | 614 / 575 | 614 / 614 | 23,989 / 29,850 |
| Second call | 200,001 | 498 / 502 | 610 / 610 | 614 / 614 | 28,628 / 30,147 |
| 25% more | 49,998 | 458 / 458 | 610 / 610 | 614 / 614 | 27,630 / 30,152 |
| Negative first | 12 | 372 / 375 | 576 / 575 | 607 / 614 | 29,894 / 30,145 |
| Four times | 599,998 | 614 / 614 | 614 / 614 | 614 / 614 | 23,632 / 27,549 |

The default finished fixing the 614 at 9,335 and 19,113 conflicts.
With the second call, one seed 3 variable was fixed through a substitution.
With negative signs first, seed 2 eliminated seven without recording a
fixed value. We do not count these as proved units.

Here is the same comparison by conflicts. The solver reported at the first
decision at or after each threshold, at most four conflicts later. Work
includes preprocessing and is in millions.

| Schedule | Fixed by 5,000 | Fixed by 10,000 | Work to 10,000 |
|---|---:|---:|---:|
| Default | 382 / 382 | 614 / 570 | 713.98 / 697.18 |
| Second call | 498 / 502 | 610 / 610 | 713.14 / 705.50 |
| 25% more | 458 / 458 | 610 / 610 | 712.17 / 701.74 |
| Negative first | 371 / 374 | 571 / 570 | 697.05 / 696.51 |
| Four times | 614 / 614 | 614 / 614 | 723.60 / 712.80 |

The second call saved 0.85 million work units to 10,000 conflicts on
seed 2 and cost 8.32 million on seed 3. The 25% increase saved 1.82
million and cost 4.56 million. Quadrupling the budget fixed all 614 at
3,033 conflicts and cost more work at both seeds. Trying negative signs
first reached 10,000 conflicts with less work on both seeds despite fixing
fewer literals early. A changed search can visit many cheap conflicts.
This count cannot tell us whether an answer is closer.

## Controls and decision

| 2025 training control | Limit in millions | What happened |
|---|---:|---|
| School timetable, seed 2 | 700 | No answer in all four runs. Negative first reached 14,468 conflicts against 18,257 by default. |
| Circuit s38417, seeds 2 and 3 | 250 | All eight UNSAT proofs passed. The second call took 176.58 / 167.51 million against 172.36 / 170.18 by default. |
| x9, seeds 2 and 3 | 125 | All eight SAT models passed. Identical decisions and conflicts by count. A second call added 3,682 ticks on each seed. |

The controls show that changing the schedule can change unrelated search
or add pure overhead. This pilot covers one target and two fresh seeds.
It gives no estimate of a change in solved count. Keep the solver unchanged
and skip a large run of these schedules. The [split multiplier test](cnf-module-trails.md#one-resolution-step-on-the-split-multiplier)
has a clearer next question. Does deriving a short clause prevent the
specific wrong decision observed there?

## Reproduction

Use the 2025 training files and the local proof checkers. These commands
run serially on one of the two cores used in the pilot. The extra call is
`again`. The effort settings are `--backboneeffort=25` and `80` for
`effort` and `stress`, versus 20 by default, in parts per thousand.
`--backbone=2` alone selects no new schedule. `plain` records the default.
`stock` runs the untouched release build with this project's defaults.

```bash
set -e
ulimit -v 16384000
taskset -pc 35 "$$"
RUSTFLAGS='' cargo build --release --offline --locked -j1 --manifest-path solver/13-kissat-rs/Cargo.toml
pilot() { python3 tools/backbone_pilot.py "$@"; }
pilot selftest
pilot build
for s in 0 1; do pilot run 65f7145 "$s" plain; done
pilot targets
for s in 2 3; do
    pilot run 65f7145 "$s" stock plain again effort negative stress
    for f in 09cd83e 6e13978; do pilot run "$f" "$s" plain again effort negative; done
done
pilot run affe888 2 plain again effort negative
pilot capture_root
pilot replay
pilot report
```

[Run table](../benchmarks/rl/backbone_pilot_2026-12-16.tsv) and
[assignment times](../benchmarks/rl/backbone_timing_2026-12-16.tsv).
The run table counts all solver units in `first_units` and `final_units`.
Only `fixed_*` counts tracked literals. A dash means no observation.
[Driver](../tools/backbone_pilot.py) and [observer](../tools/backbone_trace.rs).
December 16, 2026. Solver 13 at `d0016d5`, Xeon Gold 6154, CPUs 34 and
35 only, 16,000 MiB per process. Local logs in `log/d96-40/`.
Bead `SAT-playground-d96.40`. No holdout or large benchmark run.
