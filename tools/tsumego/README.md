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
Black moves, and solver 13 for three.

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
