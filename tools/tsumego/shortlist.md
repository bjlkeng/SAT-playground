# Ten Go capture candidates for the Main Track

On 2026-12-27, 26 of our 34 distinct CNFs met both local timing tests.
These are the ten longest by solver 13 elapsed time. All ten have checked
SAT models. Six took over 30 minutes.
The [balanced selection](unsat.md) pairs these exact files with ten
proved UNSAT instances.

1. Use the [2026 benchmark rules](https://satcompetition.github.io/2026/benchmarks.html)
   for planning. Of 20 new instances, at least ten should take MiniSat
   over 60 seconds and the team's solver at most 3,600 seconds.
2. Keep checked solves within that range. MiniSat timed out on all ten
   below, so its column gives the cutoff, a lower bound on solve time.
3. Rank by the recorded single-core elapsed seconds before rounding.
   The manifest links identify the exact CNFs by SHA-256.

| Rank | CNF | Manifest | Solver 13 (s) | MiniSat cutoff (s) |
| ---: | --- | --- | ---: | ---: |
| 1 | `stair7-d6-k3.cnf` | [Hard](hard.tsv) | 3471.781 | 75 |
| 2 | `step8-d5-k9.cnf` | [Wide](wide.tsv) | 3215.774 | 75 |
| 3 | `steps8-d6-k2.cnf` | [Hard](hard.tsv) | 3207.691 | 75 |
| 4 | `ledge10-d4-k24.cnf` | [Hard](hard.tsv) | 3137.929 | 75 |
| 5 | `arm9-d4-k18.cnf` | [Hard](hard.tsv) | 3086.250 | 75 |
| 6 | `frame13-d4-k39.cnf` | [Wide](wide.tsv) | 2503.906 | 75 |
| 7 | `slide5-d5-k6.cnf` | [Original](suite.tsv) | 895.633 | 75 |
| 8 | `offset7-d4-k5.cnf` | [Original](suite.tsv) | 803.795 | 2250 |
| 9 | `shelf5-d5-k4.cnf` | [Original](suite.tsv) | 688.860 | 75 |
| 10 | `angle7-d4-k6.cnf` | [Original](suite.tsv) | 605.855 | 75 |

Two boundaries matter. `border12-d4-k34.cnf` took 3,600.307 seconds
elapsed and 3,597.013 CPU seconds. We excluded it on elapsed time.
The first alternate, `side7-d4-k6.cnf`, took 605.790 seconds, just
0.065 seconds less than rank 10. A repeat run could reverse that order.

The measurements come from the [original 20](suite-times.tsv), the
[four wider boards](wide-times.tsv) and their [MiniSat runs](wide-minisat.tsv),
and the [ten hard cases](hard-times.tsv) and their [MiniSat runs](hard-minisat.tsv).
