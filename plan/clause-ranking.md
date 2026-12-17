# Do recent assignments predict which short clauses will propagate?

The [previous pilot](short-resolution.md) could find short implied clauses
cheaply on a split multiplier. Its decision queue ranking missed most of
the clauses that could have forced a literal. Can the assignments just
before selection tell us which clauses to keep?

**Keep the simpler ranking.** On all four fresh seeds it picked more
clauses that would propagate than the rule based on recent false pairs.
Only four of the 46 useful clauses picked by that rule had a positive
score. The earlier ranking supplied the other 42 by breaking ties.

## Test fixed before replay

1. Use the same split multiplier from the 2025 training set. Reproduce
   seed 0. Evaluate separately on fresh seeds 4, 5, 6 and 7. Compare to
   the ordinary solver at 3,000 conflicts.
2. Starting at 500 conflicts, copy the signed literal values before
   every sixteenth decision. Keep the last 64 samples. Compare the
   signed mapping from internal to external variable numbers on every
   sample. Clear history when that mapping changes. Require the same
   mapping again at selection.
3. Just before the first ordinary decision with at least 1,000 conflicts,
   recover the same modules and three-literal consequences as before.
   Score each clause by the number of samples in which at least two of
   its literals were false. Resolve ties by the previous decision queue
   ranking. Freeze the order before recording the first evaluation state.
4. Keep 512 clauses. Compare with the first 512 by queue priority and
   1,024 uniform samples of 512 without replacement. Also try random
   tie breaking to separate the score from the queue. As a diagnostic,
   count a false pair only when the third literal was unassigned.
5. Replay each selection on the next 1,024 decisions of the unmodified
   search. Count distinct clauses that could have propagated, states
   reached with extra propagation, and decisions forced in either
   direction. Count each forced literal once per state. Compare the
   history cost with candidate generation. A large run stays on hold.

## A score by hand

Resolve `¬h ∨ x ∨ z` and `h ∨ ¬y ∨ z` on the private variable `h`.
The result is `x ∨ ¬y ∨ z`. Here are three possible samples.

| x | y | z | False literals | Score increment | Would propagate |
|---|---|---|---|---:|---|
| 0 | 1 | 1 | x, ¬y | 1 | No, z is true |
| 0 | 1 | open | x, ¬y | 1 | Yes, z must be true |
| open | open | open | none | 0 | No |

The pair score is two. The diagnostic score is one. If a later state has
`x = 0, y = 1` with `z` open, both original clauses still have two
unassigned literals. The implied clause forces `z = 1`. If the next
decision sets `z = 0`, it takes the opposite value. If the next decision
is on a different variable, the extra propagation still counts.

## Results on the split multiplier

The formula has 52,092 variables and 312,356 clauses. A useful clause
here means a candidate that is unit in at least one recorded state
after ordinary propagation has finished. A state is the partial
assignment before a decision. We neither insert the candidate nor
propagate its consequences further in this replay.

On seed 0, the example from the [previous pilot](short-resolution.md#a-clause-the-search-could-use)
had no false pair in the 64 samples. The clause fell from position
1,089 to 1,284. Both rankings missed it. Among the 3,200 candidates,
124 would have propagated. The first 512 by the new rule included 13,
the earlier rule six, and uniform draws averaged 19.79. The selected
clauses would have forced one, zero and 1.42 next decisions respectively.

### Four fresh seeds

Here each entry counts useful clauses. The earlier rule first prefers
a clause with a false literal at selection, then two variables near the
front of the decision queue. The final column gives the mean of 1,024
uniform draws and the middle 95% of those draws on that search.

| Seed | Eligible | Useful in full set | Earlier rule | Pair score with earlier rule for ties | Uniform mean and range |
|---|---:|---:|---:|---:|---:|
| 4 | 2,026 | 57 | 43 | 37 | 14.61 (9–21) |
| 5 | 3,191 | 12 | 9 | 5 | 1.95 (0–5) |
| 6 | 3,195 | 5 | 2 | 0 | 0.82 (0–3) |
| 7 | 2,049 | 10 | 6 | 4 | 2.51 (0–5) |

The new rule beat the uniform mean on three seeds. It lost to the
earlier rule on **all four**, both in useful clauses and in states
with extra propagation. The totals below count a clause once per seed
and a state once even if several clauses would propagate. The last
column is a subset of the preceding one.

| Selection | Useful clauses | States with extra propagation | Forced next decision | Opposite value |
|---|---:|---:|---:|---:|
| All eligible | 84 | 738 | 24 | 5 |
| Earlier rule | 60 | 468 | 15 | 3 |
| Pair score with earlier rule for ties | 46 | 426 | 4 | 1 |
| Pair score with random ties | 18.78 | 252.07 | 2.02 | 0.33 |
| Previously unit with earlier rule for ties | 59 | 462 | 15 | 3 |
| Uniform | 19.88 | 279.28 | 4.62 | 0.94 |

All 15 next decisions forced by the earlier rule occurred on seed 5.
Three would have taken the opposite value. In contrast, the earlier
rule covered all 405 states on seed 4 and forced none of the seven
next decisions available there. A clause that forces some variable
can still leave the next decision unchanged.

### What the scores picked

The following counts explain the result after replay. A positive score
means that some pair was false in at least one earlier sample. The
second column counts distinct conflict counter values across the 64
samples. Repeated values mean that the solver made several decisions
between conflicts.

| Seed | Distinct conflict counts | Positive scores | Of those, useful later | Useful clauses with a zero score selected by tie breaking |
|---|---:|---:|---:|---:|
| 4 | 3 | 94 | 0 | 37 |
| 5 | 4 | 420 | 3 | 2 |
| 6 | 2 | 522 | 0 | 0 |
| 7 | 4 | 30 | 1 | 3 |

1. **Most of the later opportunities had no earlier false pair.** Of
   84 useful clauses, 80 scored zero. At seed 6 the 522 positive scores
   filled the selection and displaced all five useful clauses. Breaking
   ties randomly brought the total close to uniform sampling. Requiring
   the third literal to be open in the earlier sample gave a positive
   score to just 100 candidates across the four seeds, only one useful.
2. **The current assignment mattered differently across seeds.** The
   insertion rule needs two open literals for the two watches, the
   literals monitored by the solver for propagation. On seeds 4 and 7,
   selection came at decision levels 895 and 1,122. This excluded 1,176
   and 1,155 candidates. Of the remaining clauses with one literal
   already false, 56 of 823 were useful on seed 4 and zero of 336 on
   seed 7. Seeds 5 and 6 started at decision level zero.
3. **Recent samples shared much of their search history.** The oldest
   retained sample on every fresh seed came at 984 or 985 conflicts.
   The solver then had long stretches without a conflict. The score can
   count the same pair repeatedly while the same assignments remain in
   effect. This pilot does not test sampling once per conflict.
4. **History added cost.** The variable values and signed mapping used
   6.79 MiB combined, excluding small allocation headers and sorting
   storage. Copying samples, checking variable identities and scoring
   candidates took 7.04 to 9.23 ms of CPU time per fresh run, alongside
   49.82 to 53.16 ms for the original candidate generator and ranking.

**Stop this ranking experiment.** The new score cost time and displaced
useful clauses. Four seeds on one training formula tell us little about
other families. The repeated draws measure variation for a fixed search.
The rankings have yet to demonstrate a reduction in solving time.
Keep solver defaults unchanged and defer a broad benchmark.

The [live insertion pilot](live-clause-ranking.md) subsequently tested
both rankings on six training formulas. Each answered the same ten of
twelve cases as the default. Both increased total CPU time on those ten.

## Checks

The first implementation cleared the samples whenever the solver
deleted learned clauses. On seed 0 this discarded the history just
before selection, after 179 samples had been taken. Deleting clauses
can leave all the variable numbers unchanged. I stopped that run and
changed the check to use the mapping itself before evaluating any
ranking. The ranking rules and seeds stayed fixed.

For each run the driver checks the final work counters and proof files
against a run without the observer. It derives the candidates again from
the saved CNF and recomputes the scores in Python from the saved samples.
It also checks that every recorded decision state has finished ordinary
unit propagation on the clauses present at selection. All five pairs
matched on the full work counter line and the three proof files. Each
run reached its conflict limit without an answer. Seed 0 reproduced the
earlier ordered list of all 3,200 candidates and the complete 1,024
decision trace. All 201 private unit tests and nine solver smoke tests
passed, including model and proof checks on the smoke cases.

## Reproduction

Run from the repository root with the 2025 training inputs available.
Both builds use the same Rust settings. The observer is a private copy.
The example uses one core. The pilot used CPUs 34 and 35 on a shared
Intel Xeon Gold 6154 host with a 16,000 MiB address space limit per process.

```bash
set -e
ulimit -v 16384000
taskset -pc 35 "$$"
export CARGO_BUILD_JOBS=1 RUST_TEST_THREADS=1
bash tools/smoke_test.sh solver/13-kissat-rs
python3 tools/clause_ranking.py build
cargo test --offline --locked --manifest-path log/d96-41/private/Cargo.toml --bin sat-solver
python3 tools/clause_ranking.py selftest
python3 tools/clause_ranking.py stock 0 4 5 6 7
python3 tools/clause_ranking.py trace 0 4 5 6 7
python3 tools/clause_ranking.py report
```

The [driver](../tools/clause_ranking.py) writes the logs, histories,
snapshots, proofs and table under `log/d96-41/`. The [Rust
observer](../tools/clause_ranking.rs) counts CPU time for collecting
samples, generating candidates and scoring them separately. The scoring
timer includes sorting. These timers exclude writing the history and
recording the later search for replay. The sample timer covers the copy
and allocation, including samples later overwritten. It omits checking
whether a decision should be sampled.


The [run table](../benchmarks/rl/clause_ranking_2026-12-16.tsv) has six
rows per seed. `all` measures the full set. `queue`, `pairs`, `past_unit`,
`uniform` and `random_ties` are the five selections above. Fields ending
in `_us` are CPU microseconds. `partial` counts candidates with one
literal false at selection. `pair_seen` and `unit_seen` count candidates
with positive scores under the two definitions. The matching `_useful`
fields count those that could propagate later. `cutoff` is the last
selected pair score. `forced` counts distinct literal and state pairs.
`episodes` counts consecutive runs of states forcing the same literal.
`opposed` counts states forcing both signs of one variable. There were
none. The `_lo` and `_hi` columns give the 26th and 999th sorted values
of the 1,024 draws.

December 16, 2026. Solver 13 at `d3dbcf3`. Training formula
`gm16spctrc`. Bead `SAT-playground-d96.41`.
