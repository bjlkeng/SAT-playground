# Twenty Go capture benchmarks

Can we keep the two positions that challenged MiniSat and still supply
enough instances that our own solver can finish within an hour? On one
logical CPU, solver 13 solved both pilots in under 14 minutes. Nineteen
of the twenty instances meet both local timing tests.

1. Run Kissat 4.0.4 and solver 13 with their defaults on the two
   [7×7 pilots](open.md). Check the four SAT models against the original
   clauses. Replay each setup and opening against every legal defense.
2. Keep the pilots and twelve other instances from the Go experiments.
   Choose six more boards by direct play. Vary the number of open points,
   the shape of the white chain and the allowed setup stones. Include
   budgets just below the minimum needed to win.
3. Measure the new boards with MiniSat. Collect enough solver 13 times
   to test the Main Track requirement. Check every answer, including
   those initially solved only by direct play.
4. Regenerate every file from the diagrams. Compare against the timed
   inputs byte for byte and check the hashes again after compression.
5. Run solver 13 on the six remaining inputs, one at a time with the
   same binary as the pilots. Check each model and replay the game.
   Keep all twenty files unchanged.

## The two pilots

| Target | Kissat | Solver 13 | Kissat conflicts | Solver 13 conflicts | Peak RAM in GiB, Kissat / solver 13 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Pair | 504.5 s | 605.8 s | 16,122 | 23,682 | 9.30 / 7.66 |
| Single | 964.3 s | 803.8 s | 22,801 | 21,087 | 13.17 / 8.15 |

All four runs returned SAT. Each solver found a different setup and
opening on each board. On the pair, Kissat opened at F5 and solver 13
at D6. On the single, Kissat opened at B5 and solver 13 at C6.

Kissat saved 101 seconds on the pair. On the single, solver 13 saved
160 seconds compared with the successful Kissat run. Kissat first ran
out of address space on that input at 739 seconds when trying to grow
a 256 MiB allocation to 512 MiB. The table uses its separate retry at
30,000 MiB. All other runs used 16,000 MiB. The peak column reports
resident memory, which can be below the address space limit even
when an allocation fails.

These are single runs with a 1,900-second elapsed limit. The two
formulas differ in size and in their winning setups. The results show
no consistent speed winner. Solver 13 had a lower peak on both.

## Why include the same diagram twice?

The [pool](boards/pool7.txt) is the only repeated diagram. The four
optional setup stones are F7, G6, E5 and F5. Call their variables
$a,b,c,d$. Black has nine moves in both instances.

1. At budget one the implied clause $\neg a \lor \neg c$ excludes
   placing both F7 and E5. The empty setup and all four single stones
   fail. Solver 13 proved UNSAT in 137.7 seconds.
2. At budget two, the corresponding triple clause
   $\neg a \lor \neg b \lor \neg c$ allows $a=c=1$ and forces
   $b=0$. The other triple with $d$ forces $d=0$.
   Place F7 and E5 and open at F6. This setup is the only win among
   eleven legal setups. Solver 13 found a model in 214.4 seconds.

The generator represents each budget with a sequential counter,
a circuit tracking how many true inputs have occurred so far. The
clauses above express its consequences on the setup variables.

## Selection and checks

The [2026 Main Track benchmark rules](https://satcompetition.github.io/2026/benchmarks.html)
call for 20 instances unseen in earlier competitions. At least 10 should
take MiniSat longer than a minute and the participant's solver at most
an hour. We use those rules as a planning target for the next competition.
All diagrams and formulas come from this project's Go experiments.

- The suite contains 14 SAT and 6 UNSAT cases on 19 diagrams, from
  3×3 to 8×8. Deadlines range from 3 to 12 Black moves. Removing
  comments still leaves 20 distinct CNFs.
- MiniSat ran for over 60 seconds on 19 cases. One finished in 59.45
  seconds and is excluded from the qualifying count. Solver 13 finished
  all 20 in less than 15 minutes each. The [six later runs](wide.md)
  took 247.6 to 895.6 seconds. All six returned SAT.
- A timeout above 60 seconds establishes only the MiniSat lower bound.
  On large inputs it can expire during simplification. The results depend
  on hardware, load and solver versions. Some of the qualifying times
  are close to the cutoff.
- Each model was checked clause by clause. The independent Go checker
  replayed the decoded setup and opening. For every UNSAT case a proof
  was checked against the original input. On two cases the first check
  of the preliminary derivation failed at 16,000 MiB. Both passed at
  30,000 MiB. We also prefixed the derived unit clauses to the
  clausal proofs and checked the combined proofs directly.
- The DIMACS checks covered variable numbers, clause and variable
  counts, and repeated or complementary literals within each clause.
  The archive contains only the 20 plain CNFs. The answer key and
  timings are separate.

## Reproduce the files

Run from the repository root. Choose one available logical CPU. The
plain files take 13,830,397,515 bytes. The generator writes one at a
time and checks each SHA-256 digest before keeping it. An existing file
is checked and reused. A mismatch stops generation.

```sh
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-cnf --only pool7-d9-k1.cnf
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-cnf
taskset -c 35 python3 tools/tsumego/suite.py /tmp/go-cnf --check-only
```

The [manifest](suite.tsv) lists the diagram, maximum additional black
stones, deadline in Black moves, encoding, sizes and hashes. The four
encodings share the rules in the [generator documentation](README.md).

| Encoding | Meaning |
| --- | --- |
| full | Explicitly expand every defense, retaining the original gate order |
| fixed | Use the compact final defense and retain the initial target chain |
| tracked | Also retain White extensions known to belong to the surviving chain |
| reachable | Track extensions, contract the original chain and omit unreachable reply histories |

[Suite timings](suite-times.tsv) include earlier measurements on the
same files. A timeout row records the elapsed cutoff.
MiniSat 2.2.1-8build1 ran with defaults. The new MiniSat
screen used 75 seconds. Solver 13 used defaults, with proof logging on
the UNSAT runs and the earlier 5×5 edge run. The two pilot comparisons
and the last six runs used normal model output only. For those six runs
we set a 32,000,000,000-byte address space limit and a 5,000-second
elapsed limit using the [2026 Main Track rules](https://satcompetition.github.io/2026/tracks.html)
as a guide. [Pilot measurements](pilots.tsv) include
the failed allocation and both CPU and elapsed seconds. Points are
numbered from zero at the top left in row order. All new runs used CPU
35 on a shared host. Generation, checking and packaging are separate
from the solve times.

The local run directory is `log/tsumego-suite-2026-12-25/`. It includes
the binary hashes, solver logs, checks, models and proofs. The Beads
task is `SAT-playground-k53`. The last six runs are in
`log/tsumego-wide-2026-12-26/` (`SAT-playground-cnz`).
