# Constructing a forced capture in Go

Can Black add at most K setup stones and then capture the marked white stone
within D Black moves, whatever White plays? Each input is a full square board.
The diagram uses these characters.

| Character | Initial contents |
| --- | --- |
| `@` | White stone to capture |
| `O` | Other White stone |
| `X` | Black stone |
| `?` | Black setup stone or empty |
| `.` | Empty |

All empty points are playable. A setup is accepted if every connected chain
of one color has a liberty, an adjacent empty point. There is no prior move
and no requirement to reach the setup from the empty board. Play uses
orthogonal adjacency, capture before the suicide test, no suicide, and
simple ko, which forbids restoring the board from before the opponent's
last move. Two consecutive passes end play. Capturing the target ends the
problem immediately. UNSAT means the deadline cannot be met. It says
nothing about permanent life or the score.

The [20-instance benchmark suite](suite.md) includes a reproducible
generator, file hashes, checked answers and timings for both 7×7
pilots on Kissat and solver 13. The [larger positions](wide.md) use a
separate manifest. Two took 30 to 60 minutes on solver 13.
[Ten more hard instances](hard.md) include six checked SAT cases and
four solver 13 timeouts. Use `suite.py --hard` for those ten or `--timeouts`
for the five timeouts across both later sets.

The [competition shortlist](shortlist.md) records the ten longest
solver 13 runs that met both timing criteria across the three sets.
The [balanced selection](unsat.md) pairs those ten SAT cases with ten
proved UNSAT cases, including two solver 13 timeouts. Use
`suite.py --competition` for all 20 or `--unsat` for the ten UNSAT files.
The [submission instructions](submission/README.md) cover the one-page
benchmark description, ZIP contents and checks before registration.

The experiments compare MiniSat with direct Go search at
[four and five](depth.md), [six to eight](deep.md) and
[nine to fifteen Black moves](large.md). On [more open boards](open.md),
two four-move problems took over 30 minutes each on MiniSat. Both have
verified SAT models. For deep problems use
`--compact --track-chain` to omit replies on points that must still
belong to the target chain. With few possible setups and empty points,
add `--reachable` to expand only histories possible under legal play.
It enumerates legal setups, so it can be expensive on open boards.

## Run from the repository root

Use a fresh output path. Generation prints the variable and clause counts.
The example assumes the release build of solver 13 exists.

```sh
python3 tools/tsumego/encode.py tools/tsumego/boards/toy5.txt 2 2 /tmp/toy.cnf
solver/13-kissat-rs/target/release/sat-solver /tmp/toy.cnf > /tmp/toy.out
# A SAT answer has exit code 10.
python3 tools/tsumego/check.py /tmp/toy.cnf /tmp/toy.out
python3 tools/tsumego/test_tsumego.py
```

The checker verifies every clause and replays the decoded setup and opening
against all legal replies. It searches for Black's continuations independently.
Point numbers in the comments and checker output start at zero at the top left
and run across each row. The test compares answers on small diagrams with
exhaustive play. It uses the repository's Python DPLL solver for one and two
Black moves, and solver 13 for three through eight.

## Worked example

```text
    A B C D E
 5  . . . . .
 4  . ? X ? .
 3  ? . @ . ?
 2  . ? X ? .
 1  . . . . .
```

1. Choose B4 and B2 as setup stones. C3 has two liberties, B3 and D3.
2. Play D3. If White extends at B3, the two white stones have only A3 left.
   Black takes both at A3.
3. If White passes or plays elsewhere, Black captures at B3.

Six of the fifteen pairs work. A single stone never suffices. For example,
with B4 alone, after D3 and B3 the liberties A3 and B2 both remain.

## Encoding

1. Share the setup variables and bound their sum by K. For every Black turn
   before the last, choose exactly one move and check vacancy and legality.
   A Black pass cannot force a win because White can pass too.
2. Compute captures by testing which stones connect to a liberty. Eliminate
   points one at a time, recording which neighbors connect through each
   occupied point, then recover reachability in reverse order.
3. For every White point and pass, require a win only if the target remains
   and that reply is legal. Each reply gets its own subsequent Black choices.
   Setup and earlier choices are shared. A model specifies a strategy.
4. On Black's last turn a surviving target can be captured exactly when it
   has one liberty. The capture itself prevents suicide, and cannot restore
   a previous board containing the target. Encode this test directly.

The generator shares identical AND gates across branches and writes only
gates used in the final constraints. A gate is encoded in both directions.
The number of White reply histories can grow exponentially in D. Test a
small diagram before increasing the depth.

## One-core pilot, 2026-12-25

Would a third Black move make constructing the setup hard enough for a
competition benchmark? We tried 18 formulas on six diagrams. The miniature
example above was the first test. On the corner diagram the three points
next to the target must stay open until play. The other four diagrams have
a connected, comb-shaped white chain and allow setup on all empty points.

1. Generate each row of [timings.tsv](timings.tsv) from its diagram, budget
   and depth. For example, the largest formula comes from
   `python3 tools/tsumego/encode.py tools/tsumego/boards/comb8.txt 28 3 /tmp/comb8.cnf`.
2. Time MiniSat on every formula. Rerun the slow cases with longer limits.
   Time solver 13 with proof logging on selected formulas. Use a separate
   run with `--structclauses=0` to test the effect of skipping structural
   preprocessing on 7×7. The two runs use the same CNF.
3. Check solver 13's SAT assignments against the clauses, then check their
   decoded setups and openings by direct play. Check its UNSAT certificates
   with the repository proof checker. MiniSat is a timing reference. It
   emits no proof in these runs.
4. Cross-check the tight budgets below by enumerating all remaining choices
   directly on the board. The generator does not use this simplification.

### Why one more setup stone matters

The 5×5 comb has eleven liberties. With eight setup stones, at least three
remain. White can always pass, so Black must fill a liberty on **every**
move in that line. This rules out any setup stone off the original
liberties. It leaves just 165 ways to choose the three open liberties. For
each choice, test Black's legal moves against all White defenses. None wins.

With nine stones, leave B5 and C5 open. Play C5. If White plays B5, take
at A5. Otherwise take at B5. The same construction on the top row works
on 7×7 and 8×8 as well. We checked every legal reply including pass, nine
on 5×5, eleven on 7×7 and seventeen on 8×8. The 29-stone result on 8×8
comes from direct play only.

| Board | Liberties | Losing budget | Triples tested | Winning budget | Clauses at losing budget | MiniSat there |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 5×5 | 11 | 8 | 165 | 9 | 791,943 | 1.72 s |
| 7×7 | 25 | 22 | 2,300 | 23 | 8,062,893 | 28.52 s |
| 8×8 | 31 | 28 | 4,495 | 29 | 19,393,797 | 85.43 s |

The 8×8 formula alone took MiniSat over a minute. It occupied 429,460,603
bytes. MiniSat reported 5.25 CPU seconds parsing and 39.96 simplifying,
then 8,703 conflicts in search. Its total CPU time was 82.53 seconds. The
wall time includes process startup and exit. Direct Go search with the
liberty bound took 17.7 seconds on this diagram. Larger formulas can take
longer because they represent many replies even when only a few matter.

Every two-move formula took MiniSat at most 0.36 seconds, including 9×9.
On the 5×5 corner diagram, two stones failed and three worked in at most
1.62 seconds. Forcing three open liberties alone did little here.

Solver 13 spent the whole 80-second limit before its first decision on the
7×7 formula with 22 stones. With the structural clause limit set to zero,
it made 60,767 decisions and 12,696 conflicts in the same time without
finishing. With 23 stones that setting found a model in 13.00 seconds.
The default limit already skips most structural preprocessing on 8×8
because its CNF exceeds ten million clauses.

On 8×8 the first 200-second run ended with 14,343 conflicts. In a separate
run with a 700-second limit, solver 13 proved UNSAT in 377.36 seconds after
24,313 conflicts. The proof checker accepted the 590,512,102-byte proof.
This is the only case in the pilot above a minute for MiniSat and below
an hour for solver 13. The other seventeen were too easy for MiniSat
under the [2026 Main Track criteria](https://satcompetition.github.io/2026/benchmarks.html).
The next experiment should vary the shape of the white chain and the
positions of forced empty points, keeping three Black moves. The 8×8
result alone gives no estimate of how often other shapes will qualify.

### Measurement details

- One logical CPU (0) on an Intel Xeon Gold 6154 at 3.00 GHz. The process
  address space was limited to 16,000 MiB. One timing per configuration,
  in seconds of elapsed time, excluding generation and answer checking.
  Other jobs on the machine and code placement can affect the times.
  These measurements do not establish performance on competition hardware.
- Ubuntu MiniSat 2.2.1-8build1 with default options through the repository
  reference runner. Log directory names starting with `log/bench-minisat-2026-12-25-`
  end in `17-16-44`, `17-20-01`, `17-21-11` and `17-28-45`. The table
  reports the last run for each formula. We discarded an initial 8×8 run
  because review checks shared its CPU.
- Solver 13 release binary saved from the working directory at HEAD
  `35a883f`, SHA-256
  `8aeaaad36b9edbb3731bb6c8300a16c6f1dc3e727e9434a7efec41f00482b4aa`.
  Local data, generation and measurement scripts, direct enumeration,
  CNFs, models and proofs are in `log/tsumego-2026-12-25/`. A dash in
  the table means no run or no applicable check. The conflicts column
  counts the main search only. Other reasoning can finish a formula
  before that search starts.
- The test suite gave 1,028 matching outcomes. Review compared another
  400 fixed diagrams with direct search. Source and results are tracked
  under `tools/tsumego/`, experiment `SAT-playground-bi1`.

## Can the same question use fewer clauses?

The three-move question has the following quantifiers. A quantified Boolean
formula (QBF) allows both existential and universal choices.

```text
∃ setup, Black 1   ∀ White 1   ∃ Black 2   ∀ White 2   ∃ Black 3
```

The setup uses **at most** K additional black stones. Black 1 is shared
across all defenses. Black 2 can depend on White 1. Only legal replies
matter, pass included. A capture at any earlier turn wins. This is at most
five individual turns. We write ordinary DIMACS CNF by expanding the White
choices and sharing Black's earlier choices. The last Black move is already
implicit in the one-liberty test. No QBF solver is needed.

### What can White do on the last defense?

```text
    A B C
 3  . . .
 2  . . .
 1  . @ X
```

1. Allow two Black moves and assert the opening variable for B2. White's
   target at B1 has only A1 left. A pass loses. Extending at A1 also
   loses because Black captures at A2.
2. White can play C2 and capture C1. Now A1 and C1 are both liberties
   of B1. Let `u` and `v` denote those liberties after this legal reply.
   With the branch fixed, Black needs the clause `¬u ∨ ¬v`. Both are true.
3. The formula with B2 fixed is UNSAT. We can detect this defense by
   testing the liberties of the adjacent black chain at C1.

Three independent options preserve the game. The default still generates
the original CNF. To reproduce the smallest 8×8 formula in this experiment,
run from the repository root with a fresh output path.

```sh
python3 tools/tsumego/encode.py --compact --fixed-chain \
    tools/tsumego/boards/comb8.txt 28 3 /tmp/comb8-small.cnf
```

1. `--compact` replaces the final enumeration of White replies. If the
   target survives, White can pass, so it must have exactly one liberty.
   Simulate the extension there. Also simulate recapture at the location
   of a single White stone taken on the preceding turn, the only move
   that could restore the previous board. Both simulations check legality.
   Any other defense must capture a black chain touching the target to
   give it a second liberty. Such a capture is legal. Each adjacent black
   chain therefore needs either a liberty already tested or at least two
   distinct liberties. To test distinctness, look for a bit in the point
   indices for which the chain can reach a liberty with bit zero and one
   with bit one. A previously tested liberty counts for both values.
2. `--fixed-chain` uses the original white chain as constants whenever
   the branch requires the target to survive. A connected chain can only
   be captured as a whole. Black's legality and capture tests still use
   the actual position. Extensions of the chain can still vary.
3. `--liberty-bound` limits the target's liberties before each Black
   turn to the number of Black moves left. White can always pass, so
   exceeding this limit loses. These clauses are logically redundant.

### One-core comparison, 2026-12-25

We generated four variants of each of the 18 original inputs. All 72
MiniSat answers matched the pilot, 12 SAT and 6 UNSAT per variant. We also
reran the original 8×8 CNF and tested the fixed chain alone on that board.
[compact.tsv](compact.tsv) gives one row per run. The labels below name
the variants in that file. These rows are for the 8×8 board with 28 setup
stones and three Black moves. Every row was UNSAT.

| Variant | Options in addition to the original | Clauses | MiniSat time | Conflicts | Propagations |
| --- | --- | ---: | ---: | ---: | ---: |
| paired | None | 19,393,797 | 118.31 s | 8,703 | 319,573,479 |
| chain | Fixed chain | 3,538,160 | 14.16 s | 5,114 | 20,269,569 |
| compact | Last defense | 5,715,956 | 45.24 s | 8,026 | 154,059,293 |
| bound | Last defense and liberty bound | 5,774,211 | 40.97 s | 4,954 | 128,387,368 |
| fixed | Last defense and fixed chain | 1,349,499 | 8.00 s | 6,355 | 29,440,926 |
| fixedplus | All three | 1,370,960 | 11.38 s | 6,691 | 45,422,772 |

The smallest encoding here has 413,393 variables and occupies 26,214,240
bytes. Compared with the original it cut clauses by 93% and propagations
by 91%, while conflicts fell by only 27%. Parsing and simplification
together fell from 56.36 to 3.20 CPU seconds. Much of the cost came from
representing the replies. The extra liberty bound helped on 7×7 with 22
stones (3.41 to 2.48 seconds) and hurt on 8×8 (8.00 to 11.38 seconds).
The slowest of the 18 runs with the last defense and fixed chain took
8.00 seconds.

The 8×8 board offers 48 setup points and 254,254,565,730,726 subsets of
size at most 28. But 31 points are original liberties. If even one setup
stone is omitted or placed elsewhere, at least four liberties remain. White can
pass. Only **4,495** choices of three open liberties remain. Direct search
checked them all in the pilot. At this tight budget and fixed depth D,
the number of candidates is at most the number of D-element subsets of
the original liberties. This is polynomial in board area for fixed D.

We can merge positions after Black's opening too. Suppose three open
liberties are A, B and C. Playing A leaves B and C open. A different
setup leaving B, C and D, followed by D, reaches the very same board.
The first move took no white stone, so simple ko cannot distinguish the
two histories. The new test checks all 465 pairs of remaining liberties
on 8×8. It tries White extensions first, then pass, then other legal moves.
In 261 cases an extension refutes every Black continuation. The other 204
require a move elsewhere. This direct check took 0.85 seconds in Python.
It also refuted all 55 pairs on 5×5 and all 300 on 7×7.

For harder construction problems, try a setup shared across several
alternative attacks, with enough spare stones that one pass sequence
does not determine the allowed setup points.

### How large is the formula?

For each local Main Track manifest, we read the clause count from the
DIMACS header of every listed input. The percentile is the fraction of
that year's 400 formulas with strictly fewer clauses. There were no ties
at either size. An instance present in both years counts once each year.

| Year | Median clauses | Smaller than 19,393,797 | Smaller than 1,349,499 |
| --- | ---: | ---: | ---: |
| 2025 | 259,340 | 366/400 (91.50%) | 290/400 (72.50%) |
| 2026 | 126,739.5 | 383/400 (95.75%) | 305/400 (76.25%) |

### Where solver 13 spends time

Variable elimination removes a variable by resolving the clauses containing
it. On the original 8×8 formula, MiniSat reported about
2.43 million variables at conflict 100. Solver 13 still had 5.53 million
active variables after 24,264 conflicts. Variable elimination cut that
to 2.56 million. It finished 49 conflicts later. Its profile shows 180.12 CPU
seconds searching and 166.05 simplifying, including 110.43 in probing
(testing the consequences of tentative assignments). Most of its structural
preprocessing was already disabled by the ten-million-clause limit.

| 8×8 formula | Solver | Elapsed | Conflicts | Propagations |
| --- | --- | ---: | ---: | ---: |
| Original pilot | MiniSat | 85.43 s | 8,703 | 319,573,479 |
| Original pilot | Solver 13 | 377.36 s | 24,313 | 1,886,533,008 |
| Last defense and fixed chain | MiniSat | 8.00 s | 6,355 | 29,440,926 |
| Last defense and fixed chain | Solver 13 | 83.46 s | 24,755 | 356,223,116 |

The smaller formula is below that clause limit. Solver 13 derived 230
unit clauses during structural preprocessing and reached the start of
search at 28.75 CPU seconds. At that point it still had 407,185 active
variables. MiniSat reported 147,319 variables early in search. The two
solvers count work differently and only solver 13 logged proofs. These
measurements suggest more work before and during search.

We tested two explanations with solver 13, keeping the input fixed for
each comparison.

1. On the original CNF, enabling early variable elimination (`--fastel=1`)
   left 2.99 million active variables before search. The solver timed
   out after 440 seconds with 29,017 conflicts. The late drop in active
   variables in the pilot did not predict a gain from this option.
2. On the smaller CNF, disabling structural preprocessing
   (`--structclauses=0`) brought the start of search forward from
   28.75 to 2.36 CPU seconds. Wall time fell from 83.46 to 45.07
   seconds. Conflicts fell from 24,755 to 17,362 and propagations from
   356 million to 265 million. Both proofs passed independent checking.
   This option changed the search too. It explains part of the gap on
   this formula. With structural preprocessing disabled, solver 13 still
   made about nine times as many propagations as MiniSat.

### Reproducing the comparison

Run `python3 tools/tsumego/test_tsumego.py` to compare the eight option
combinations with direct play on the same 1,042 small queries each,
then check the three larger boards by pairs. The small queries include
fixed setups, fixed openings, simple ko and the C2 defense above.

All timed solver runs here used one logical CPU (35), sequentially,
with the same solver binaries and 16,000 MiB address space limit as the
pilot. The machine was shared. The first MiniSat run on CPU 0 took
85.43 seconds. The rerun on CPU 35 took 118.31 seconds with exactly the
same conflicts and propagations. Use the times to judge large effects.
Each configuration ran once. Wall times exclude generation and proof
checking. The columns `old_clauses` and `old_s` give the pilot values.
The local CNFs, profiles, proofs and the 800 header counts are in
`log/tsumego-compact-2026-12-25/`. The experiment is `SAT-playground-9oh`.
