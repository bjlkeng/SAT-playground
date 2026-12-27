# Ten proved UNSAT Go capture instances

Can we pair the [ten SAT candidates](shortlist.md) with ten UNSAT
instances that each take over 30 CPU minutes? Yes. Solver 13 finished
eight and reached the 5,000-second limit on two. A separate proof
check established UNSAT on all ten, including both timeouts.

1. Vary White's shape, the number of points available for setup,
   the setup budget and the deadline. Try reducing the budget on
   known SAT boards. Use direct Go search to identify defenses.
2. Generate the [compact encoding](README.md) with the target chain
   tracked. Each Black move can depend on every preceding White reply.
   The CNF covers all legal replies, including pass. It tests the last
   defense using liberties, the empty points next to the chain.
3. Time solver 13 on the entire CNF with proof logging on. Keep the
   original timings for two [earlier inputs](hard.md), `fold7` and
   `stem17`, after regenerating them byte for byte. Eight selected
   formulas are new to this search.
4. Use the defenses to select clauses for a separate proof on each
   input. Require a checked proof and over 1,800 seconds on both
   clocks. Keep the first ten that qualify. Run MiniSat separately.

## Why a subset proves UNSAT

Suppose the input has four clauses `(x ∨ y)`, `(z)`, `(¬x)`, `(¬y)`.

1. Take the first, third and fourth clauses. The units force both
   `x` and `y` false, which conflicts with `(x ∨ y)`.
2. Restoring `(z)` cannot give the formula a model. Every model of
   the full CNF would also have to satisfy those three clauses.

The same argument works for any subset of whole clauses. On the 17×17,
White's first reply could be restricted to pass or one of two points
(indices 1 and 50, starting at zero, in row order). We kept the
constraints for those histories and the clauses defining the gates
they use. This gave a contradiction on 1,530,274 of 114,787,138 clauses.
The benchmark still contains all 114,787,138 clauses.

The [checker](check_core.py) first matches the SHA-256 digest of the
input to the [manifest](competition.tsv). It copies complete clauses
from [byte intervals](cores/) that include the start and exclude the end.
It renumbers each variable consistently across intervals, preserving
signs. It adds no assumptions. A bad choice of defenses could make the
subset satisfiable, in which case this method would fail to prove UNSAT.

We ran solver 13 separately on each subset and used `drat-trim` to
check its DRAT proof, a sequence of clause additions and deletions
ending in a contradiction. This checks the answers independently of
the Go search. The certificates apply to the subsets. The original
full proof for `fold7` still lacks a completed check, and neither full
timeout yielded a complete proof.

This is a measure of difficulty for solver 13 on the full inputs. For
example, `inlet12` took over 43 minutes, yet a contradiction follows
from only 24,551 of its 186,552,545 clauses. A method that finds the
relevant White replies early may have much less work to do.

## Timings

All ten ran for over 30 CPU minutes even after the first progress
report with conflicts. On `stair7` that report came at 205.72 CPU
seconds, leaving 2,123.55 − 205.72 = 1,917.83 CPU seconds. That
interval includes subsequent simplification and proof output.

K is the maximum number of Black setup stones. D counts Black moves.
The result and times are for the full CNF. Peak is resident memory.
The last column counts original clauses in the separate proof input.

| Board | K | D | Solver 13 | CPU s | Elapsed s | Peak GiB | Subset clauses |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| [stair7](boards/stair7.txt) | 2 | 6 | UNSAT | 2,123.550 | 2,126.234 | 14.90 | 449,193 |
| [shore8](boards/shore8.txt) | 5 | 5 | UNSAT | 2,228.262 | 2,230.408 | 18.03 | 57,087 |
| [inlet12](boards/inlet12.txt) | 9 | 5 | UNSAT | 2,604.163 | 2,606.425 | 17.87 | 24,551 |
| [alcove7](boards/alcove7.txt) | 2 | 6 | UNSAT | 2,930.040 | 2,933.348 | 22.97 | 53,480 |
| [corner8](boards/corner8.txt) | 2 | 6 | UNSAT | 3,140.035 | 3,144.588 | 21.78 | 905,723 |
| [arm9](boards/arm9.txt) | 17 | 4 | UNSAT | 3,322.421 | 3,325.265 | 22.58 | 810,496 |
| [fold7](boards/fold7.txt) | 8 | 5 | UNSAT | 3,464.610 | 3,468.370 | 24.86 | 1,446,616 |
| [cove6](boards/cove6.txt) | 2 | 6 | UNSAT | 3,806.184 | 3,862.377 | 14.79 | 1,952,290 |
| [bay10](boards/bay10.txt) | 22 | 4 | timeout | 4,976.589 | 5,002.414 | 24.90 | 820,490 |
| [stem17](boards/stem17.txt) | 78 | 3 | timeout | 4,996.246 | 5,001.548 | 15.32 | 1,530,274 |

The [20 candidates](competition.tsv) have 20 different digests and
18 diagrams. Two pairs differ by one setup stone. On `stair7` at
six moves, K = 2 is UNSAT and K = 3 is SAT. On `arm9` at four
moves, K = 17 is UNSAT and K = 18 is SAT. In each case these results
determine the exact minimum budget, since a larger maximum still
permits all setups under the smaller one.

The [2026 Main Track benchmark criteria](https://satcompetition.github.io/2026/benchmarks.html)
ask for 20 new inputs with at least ten taking MiniSat over a minute
and the team's solver at most an hour. **Seventeen meet both timing
tests locally**, the ten SAT cases and seven UNSAT cases. Only
`cove6`, `bay10` and `stem17` missed the hour. MiniSat 2.2.1-8build1
reached the 75-second cutoff on every UNSAT input. This includes
parsing, so it gives a lower bound on total time only.

The [timing table](competition-times.tsv) keeps solver results separate
from the verified answers in the manifest. CPU time is user plus system
time for the solver process. Elapsed time includes input, output and
shutdown, up to 2.414 seconds past the cutoff. Generation and proof
checking are separate. Dashes indicate a missing or inapplicable
measurement. The earlier SAT runs have MiniSat cutoffs only.

We used up to four cores on a shared Intel Xeon Gold 6154 host, one
core per process. A separate solver experiment ran at the same time.
The 5,000-second elapsed and 32,000,000,000-byte address space limits
follow the [2026 Main Track limits](https://satcompetition.github.io/2026/tracks.html).
MiniSat had 30,517 MiB. Each full run is a single measurement with the
same solver 13 build as the preceding Go search. Other machines, solver
builds and simultaneous work can change the timings.

## Other cases

Three more proved UNSAT cases finished under 30 minutes. Two runs
still in progress when the tenth proof qualified also passed 30
minutes. We held both in reserve. The 8×8 repeats another SAT diagram
and the 9×9 missed the hour by 14.899 elapsed seconds.

| Other UNSAT input | CPU s | Elapsed s |
| --- | ---: | ---: |
| `bend7-d5-k10.cnf` | 1,521.100 | 1,522.624 |
| `elbow6-d7-k1.cnf` | 1,625.780 | 1,627.433 |
| `bank6-d5-k5.cnf` | 1,712.457 | 1,714.495 |
| `step8-d5-k8.cnf` | 2,173.898 | 2,175.888 |
| `loop9-d4-k18.cnf` | 3,611.461 | 3,614.899 |

The local `release/reserves.tsv` lists these five files and their hashes.
For future internal benchmarking, `release/solver13-timeouts.tsv` combines
the earlier five full timeouts with `bay10`. It lists `stem17` once.
The existing `--timeouts` selection is unchanged.

## Reproduce

Run from the repository root. Choose an available CPU in place of 23.
The 20 plain CNFs take 74,670,279,080 bytes. For just the ten UNSAT
files, use `--unsat` in place of `--competition` in both commands.
Those take 43,870,910,999 bytes.

```sh
ulimit -v 31250000
taskset -c 23 python3 tools/tsumego/suite.py /tmp/go --competition
taskset -c 23 python3 tools/tsumego/suite.py /tmp/go --competition --check-only
```

To produce and check fresh subset proofs, build solver 13 in release
mode and put `drat-trim` on the path or under `tools/checkers/drat-trim/`.
The checker disables the solver's structural clause additions for
these separate runs so each certificate can be checked with DRAT alone.

```sh
taskset -c 23 python3 tools/tsumego/check_core.py /tmp/go \
    --solver solver/13-kissat-rs/target/release/sat-solver
```

Alternatively, unpack the proof archive into `/tmp/go-proofs` and use
the command below. The checker uses the intervals in the repository.
Both the generator and checker accept `--only stem17-d3-k78.cnf` to
select a single file.

```sh
taskset -c 23 python3 tools/tsumego/check_core.py /tmp/go --proofs /tmp/go-proofs
```

Local runs are in `log/tsumego-unsat-2026-12-27/`. The `release/`
directory contains the 20-file archive, the UNSAT-only archive,
the proofs with copies of the intervals and the archive checksums.

We checked the contents of each archive, replayed the ten archived
proofs and generated ten fresh proofs with a second solver 13 build.
Regenerating `cove6` from its board gave a byte-for-byte match.
The timed solver binary has SHA-256
`8aeaaad36b9edbb3731bb6c8300a16c6f1dc3e727e9434a7efec41f00482b4aa`.
The Beads task is `SAT-playground-81x`.
