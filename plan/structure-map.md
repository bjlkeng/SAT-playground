# The structure map: higher-level information in the hard formulas, and how to use it

December 20, 2026. Epic `SAT-playground-d96`, bead `SAT-playground-d96.46`. No solver source and no
default changed. The 2026 holdout was not read. The per-formula table is
`benchmarks/rl/structmap_2026-12-20.tsv`; the four group reports, their scripts and every log are in
`log/structmap-2026-12-20/` (not in the repository). A follow-up on scheduling, exact cover and
list colouring is `plan/structure-map-followup.md` (2026-12-21, bead `d96.75`); the build round of
2026-12-21 (beads `d96.47` to `d96.51`, `d96.87`) and the ideas filed for later (`d96.52` to `d96.86`)
follow from both. What the five steps of that round gain on the clock is in the solver README, "The five
steps of 2026-12-21 together" (2026-12-22, bead `d96.104`).

## The question

The owner, after the parts pass went on by default: "it feels like we need to utilize higher level
info. We have a bunch of passes for refuting things for structures we can detect, and XOR stuff to
help during the search. Analyze the remaining unsolved (and other hard instances), and group them
into higher level info we can extract from the CNF. For each one, generate several ideas for how we
can use that info in solving (or perhaps we are missing an additional refutation pass)." Structure
that repeats across formulas comes first; a formula-specific idea only where nothing general fits.

## Terms

- A *row* is a clause of positive literals ("this square is covered by one of its dominoes"); a
  *column* is an at-most-one constraint over literals of rows. *Hall's condition*: k rows that share
  no literal need k different columns; fewer columns refute the formula.
- A *RUP clause* is a clause that unit propagation proves: setting all its literals false
  propagates to a conflict. A *RAT step* adds a clause with a literal l such that every resolvent
  with a clause on ¬l is a RUP clause; a clause over a variable that no clause yet uses is the
  simplest case (a definition). *DRAT* and *VeriPB* are the proof formats our solver writes (clauses, and
  pseudo-Boolean reasoning); the *proof gate* is the repository's checker that runs drat-trim and
  VeriPB on them.
- *Lex-leader clauses* keep, of every set of models that a symmetry maps onto each other, the one
  that is smallest in a fixed variable order.
- The *structure stage* is our solver's steps before the search. In standard terms: the *matching
  pass* tests Hall's condition on the rows and columns it reads from the file; the *counting pass*
  makes the same argument by counting rows against at-most-one constraints; the *reader of
  cardinality constraints* recovers "at least k of these literals" from many encodings, and its
  *demand check* adds such a constraint up against at-most-one constraints at the root; the *parts
  pass* bounds one cardinality constraint whose other clauses fall into parts that share no
  variable, by asking a helper solver about each part; the *cutting-planes pass* is a helper solver
  with cutting-planes conflict analysis over the recovered cardinality constraints. The stage does
  not run above 10M clauses.
- A *miter* asks whether two circuits can give different outputs on one input. *Congruence closure*
  merges gates of the same kind with equal inputs. *SBVA* is a published preprocessor that adds variables to compress
  clauses. *Algorithm X* is Knuth's backtracking search for an exact cover. *GF(2)* is arithmetic
  modulo 2 (XOR is addition, AND is multiplication).
- Other steps of ours named below: the *free-choice reading* gives variables roles (choices,
  definitions, free) and its *walk* is a local search over the choices; the *control split* splits
  a circuit's search into cases over a control word; the *parity engine* does Gaussian elimination
  over XOR constraints in the search; the *input enumeration* evaluates every value of a circuit's
  few inputs; the *number pass* and the *weighing-puzzle pass* are off. A *tick* is a unit of our
  solver's work clock. *Stable mode* is kissat's search mode with long-term variable scores; the
  *incremental mode* asks one solver many questions under assumptions.
- Outside tools: *Satsuma* (symmetry detection), *Exact* (a pseudo-Boolean solver with cutting
  planes), *CP-SAT* (a constraint solver), *AMSAT* (a 2023 solver of the MiniSat line), *pblib* (a
  library of cardinality encodings), *march_cu* (a lookahead solver that writes cubes).

## The result

**The solver already has most of the arguments these formulas need. What it lacks is the reading
that hands those arguments the right constraints.** Four kinds of hidden structure gave answers once a
script wrote them out: at-most-one constraints that the encoding hides behind auxiliary variables or
gates, complete bipartite blocks of clauses, one cardinality constraint over a graph with a small cut,
and a rank argument over polynomials. In each case an existing step of ours then finished the job in
seconds to minutes: the matching, counting or symmetry pass at the root, or the default search on a
rewritten or smaller formula. A fifth finding is a schedule: kissat's initial fast variable
elimination, which is off, refutes the four hash-table formulas that both default runs of
2026-12-16 leave unsolved, in about a seventh to a fifth of the time of the fastest refutations
by other default runs.

37 of the 285 hard formulas read got an answer in this work (36 when first written; the station
model was confirmed on 2026-12-21, see below), 22 of them formulas that both default
runs leave unsolved. 11 of the 22 are checked from end to end, and 2 more except one reading step:

| what was written out or changed | formulas (unsolved / all) | answer, time | how it is checked |
|---|---|---|---|
| "not both" clauses implied by unit propagation, added to the file, or kept with the rows alone | `satch2ways` 2, `mchess` 7, `php18` 1 (5 / 10) | no model: the matching pass in 14 s and 23 s; the counting pass (the symmetry pass on `php18`) at the root, with no conflict | every added clause implied by unit propagation over the original (my own check, with a control); every refutation accepted by the proof gate (my runs) |
| complete bipartite and product blocks written with one or two new variables a block | `reg-n` 4 (4 / 4) | no model: 3.6 s (`L2`), 11 s (`L3`) | every model of the original extends to the rewritten file (my own check); every DRAT proof accepted (my runs) |
| one independent-set question asked of half of the graph, the 630 edges across dropped | `1-ZC-512` 4 (4 / 4) | no model: `K-67` 65 s, `K-65` 466 s; `K-63`, `K-64` 19 s with the half's symmetry broken | the edges, the half and the map between the halves checked against the file (my own check); the half's DRAT proofs accepted (agent B1's runs). Not checked by a tool: that the file's counter means "at least K of the 512 vertices" (our reader's reading), and for `K-63`, `K-64` the symmetry-breaking step |
| the 196 equations of a rank argument, a subset of the formula | `Nb44T6`, `Nb54T6` (2 / 2) | no model: 27 s and 26 s | the subset's DRAT proof accepted by drat-trim (agent C's run); that it is a subset rests on the reading script |
| pairs implied by a tight cardinality argument; a construction from a known algorithm | `sgen3`, `sgen1`, `Nb13T165` (2 / 3) | models in 1.2 to 70 s; `sgen` at 3 of 3 seeds | every model checked against every clause |
| kissat's initial fast variable elimination switched on | hash tables 9 (4 / 9) | no model: 211 to 388 s; as shipped 1,199 to 1,784 s, or no answer at 1,800 s (the fastest refutations of the four by other default runs: 1,658 to 1,841 s) | one run each at seed 0, no proof written; on a smaller hash table (size 10, not a hard formula) the same path's proof passes drat-trim |
| other leads | `bphp`, `hgen`, `Folkman-190`, a random circuit (1 / 4) | 0.9 s to 193 s | `bphp`: the solver's word; the three models checked; one seed |

Three more unsolved formulas have a script's argument and no solver answer: `bvsub_19952` (a dynamic
program over a narrow chain finds no model) and `dubois50-mis-99` and `urqh1c5x5-mis-103` (covers of
50 and 25 cliques against independent sets of 51 and 26). Station repacking (`58-134003`, slow): a
reduced formula was solved in 380 s, and its model, extended by replaying the 600 removals in reverse,
satisfies all 799,432 clauses of the original (corrected 2026-12-21: my re-check of 2026-12-20 read the
run's summary log, which has no `v` lines, and reported 858 falsified clauses; the follow-up
`plan/structure-map-followup.md`, section 5, took the assignment from the solver's output file and the
repository's checker accepted it). One run, so the time is a lead only.

So the first hypothesis of 2026-12-17 ("some need stronger theories") holds with a twist: the theory
is mostly there (Hall's condition, cardinality constraints against cliques, bounds of parts, cutting
planes); the readers miss the rows and columns. The second ("better search or technique") holds for
the hash tables (a schedule), `reg-n` (a form in which the short refutation is in reach of the search)
and the random-like formulas.

## What was done

1. **The hard set.** 308 formulas of the 2023, 2024 and 2025 main tracks: 166 with no answer at
   1,800 s in both default runs of 2026-12-16, 134 solved by both with 600 s or more in one, 3 solved
   by one of the two, and 5 answered by the parts pass since 2026-12-20 (`hard.tsv`).
2. **A profile.** Today's default build ran 303 of the formulas (all but the five `1-ET` formulas
   that the parts pass answers since today) to 1,000 conflicts, with the free-choice walk off and its
   reading on, and printed every reader's and pass's line (`pre/`); two of them (`pj2002_k500`,
   `oisc-subrv-and-nested-15`) reached the 900 s limit first.
3. **Graph measures** (`graphstats.py`): clause lengths, components, a separator from breadth-first
   layers, and twin blocks (complete bipartite blocks of "not both" clauses) on 274 formulas; of the
   34 above 20M clauses, 29 were skipped by the script's size test and 5 ran out of memory while being
   read.
4. **Four readings by family**, each by a delegated agent: constraint models (group A, 102 formulas),
   graphs, designs and symmetry (B1, 78), proof-complexity and small crafted formulas (B2, 33),
   circuits and arithmetic (C, 72). Each family's encoding was read back from the clauses by a script.
   The ideas with a cheap test were tested, mostly at seed 0 and for 300 to 1,800 s, on a rewritten
   file or with an option switched (`sgen` at three seeds); several were not run, and the text says
   which.
5. **The 23 cryptographic formulas were not read** (satcoin 14, cryptography 4, cryptography-ascon
   3, crypto-cipher 1, factoring 1; 6 unsolved, 17 slow). The first agent for group C was stopped by
   the model's safeguards while it read them; the second was given the same brief with those five
   families left out (`NOTES.md`). 285 formulas were read: 160 unsolved, 117 slow, 3 solved by one
   run, 5 answered by the parts pass.
6. **Independent checks** with code of my own (`checks/`): that every clause added to a file is
   implied by unit propagation over the original (with a control: of 2,000 random pairs of row
   literals that were not derived, 1,966 were rejected), that every model of the original extends to
   a file rewritten with new variables, and that the graph of the split is the original's; the models
   I re-checked with the repository's `tools/verify_sat.py`. I ran the proof gate on the refutations
   of the covering-array, chessboard, pigeonhole and `reg-n` files; agent B1 ran it on the 1-ZC half formulas, and agent C ran drat-trim on the tensor
   core. The refutations of `bphp` and of the hash tables have no proof.
7. **Merged** the four readings by kind of structure (`merge.py`; the tables here).

## A worked example: an at-most-one constraint that the encoding hides

Three pigeons p, q, r and two holes. Rows: `(p1 ∨ p2) (q1 ∨ q2) (r1 ∨ r2)`. Hole 1 is written
pairwise: `(¬p1 ∨ ¬q1) (¬p1 ∨ ¬r1) (¬q1 ∨ ¬r1)`. Hole 2 is written as a sequential counter with
auxiliary variables s1, s2: `(¬p2 ∨ s1) (¬s1 ∨ s2) (¬q2 ∨ s2) (¬q2 ∨ ¬s1) (¬r2 ∨ ¬s2)`.

| step | what is derived |
|---|---|
| the matching pass reads its columns from the two-literal clauses of the file | hole 1 is the column {p1, q1, r1}; no clause of the file joins two of p2, q2, r2, so hole 2 is no column: nothing refuted |
| set p2 and propagate over the clauses that are not rows | s1, then s2; `(¬q2 ∨ ¬s1)` gives ¬q2; `(¬r2 ∨ ¬s2)` gives ¬r2: `(¬p2 ∨ ¬q2)` and `(¬p2 ∨ ¬r2)` are RUP clauses |
| set q2 | s2, then ¬r2: `(¬q2 ∨ ¬r2)` is a RUP clause |
| columns as largest cliques of these pairs | hole 1 {p1, q1, r1} and hole 2 {p2, q2, r2} |
| Hall's condition | three rows, two columns: no model |

In `mchess22-mixed-45percent-blocked` the same reading gives 240 columns for 242 rows. That formula
was answered by no solver of the 2023 competition; with the rows and the implied clauses alone our
counting pass refutes it at the root with no conflict.

## The map: kinds of higher-level information in the hard formulas

Each formula counts once, by the kind its reading named as the main one (`dominant` in the table;
many formulas have several kinds, the tag counts are below).

| kind of information | how it shows in the CNF | formulas (unsolved) | families | what we have for it | why it stops today |
|---|---|---|---|---|---|
| 1. at-most-one constraints hidden by the encoding, under a counting argument | rows whose literals exclude each other only through auxiliary variables, gates or binary numbers | 23 (15) | oddball 10, mutilated-chessboard 7, sgen 2, test-configuration 2, pigeonhole 1, binary-pigeon-hole 1 | matching pass, counting pass, demand check, cutting-planes pass | they read at-most-one constraints from the file's two-literal clauses, and the matching pass builds its columns greedily |
| 2. complete bipartite and product blocks | twin variables: equal sets of "not both" partners | 7 (7) | reg-n 5, hardware-verification 2 | kissat's variable addition, one round | on `reg-n` it adds 9, 3 and 1 variables within its effort; the stage is off above 10M clauses |
| 3. cardinality constraints and weighted sums | counters, totalizers, decision diagrams, pblib networks | 37 (27) | scheduling 19, maxsat-optimum 6, timetable 5, school-timetabling 4, baseball 2, itc2021 1 | reader of cardinality constraints, their engine in the search, demand check, cutting-planes pass | some networks are not read (pblib's: none on the six Break formulas); where read, adding them up neither refutes nor finds models |
| 4. one cardinality constraint over parts or a small cut | components; a breadth-first layer with few edges across | 11 (5) | independent-set 8, et-tc 2, bitvector 1 | the parts pass | it needs parts that share no variable |
| 5. finite domains and table constraints | exactly-one constraints and forbidden combinations | 26 (17) | lockchart 7, rbsat 6, knights-tour 3, subgraph-isomorphism 3, ncc 2, connm, frb, 3 more | free-choice reading and walk | random constraint problems at the threshold; nothing to read beyond the domains |
| 6. graph problems with no global structure found | random attack graphs, hypergraph colourings, cycles | 52 (25) | argumentation 24, van der Waerden 4, Folkman 3, nol 3, Schur 3, 15 more | search | 17 of the 24 argumentation formulas are one strongly connected component; no symmetry, no cardinality constraint |
| 7. symmetry | interchangeable rows, values, players | 15 (12) | social golfer 11, Kochen-Specker 2, 2 more | symmetry pass with fixing; lex-leader clauses for rows (off) | the encoding hides it (counters written in one order), or it is too large to break before the search |
| 8. orders and numbers | order encodings, transitivity clauses, sorted bits | 16 (9) | bp 10, scheduling 3, hypertree-decomposition, kakuro, clique-width | the number pass (off; closed) | transitivity and fill-in clauses are 98% of 16.8M clauses on hypertree; the pyramid's fixed ring |
| 9. unrolled frames and chains | copies of one transition relation | 21 (10) | sudoku 5, planning 4, pj 3, equivalence-chain 2, 7 more | (the frame line is closed) | time; one round of variable addition costs `FmlaImplyChain` |
| 10. gate circuits from model checking and software | AND, XOR and if-then-else gates; miters | 37 (5) | oski 12, hashtable-safety 9, oisc 3, 13 more | congruence closure, the control split, the parity engine | a schedule: elimination never runs on the hash tables; 19 of the 37 are above the stage's 10M-clause limit |
| 11. word-level arithmetic and polynomials over GF(2) | adders, multipliers, comparators, XOR of AND | 40 (28) | grs-fp-comm 12, PRP 10, trigonometric 3, grs 2, polynomial-multiplication 2, 11 more | the arithmetic, sorter and divider passes, Karatsuba | the readers do not take signed products, floating point, Picat's integers, or tensors |
| 12. not read: cryptographic families | | 23 (6) | satcoin 14, cryptography 4, ascon 3, cipher 1, factoring 1 | the input enumeration | not read in this work |

How often each kind is present at all (285 formulas; a formula has several tags): finite-domain
exactly-one constraints 111 (82 unsolved), symmetry 111 (69), gates 91 (39), cardinality constraints
78 (55), XOR 63 (21), at-most-one constraints 56 (45), frames 55 (16), word arithmetic 48 (27),
random structure 41 (23), other graph problems 40 (19), independent sets 39 (23), matchings 38 (31),
at-most-one constraints with auxiliary variables 35 (23), complete bipartite blocks 31 (19). 49 hard
formulas (30 unsolved) are above 10M clauses, where the whole structure stage is off: PRP 10, hash
tables 9, oddball 9, oisc 3, pj 3, reg-n 3 and more. Twin blocks hold 20% or more of the "not both"
clauses on 46 hard formulas (oski 12, bp 10, scheduling 10, reg-n 4).

## The kinds one by one: what is there, why we stop, and the ideas

Each idea: what it is, a toy, its reach, what is known, the cheapest test. "Missing refutation pass"
marks an argument no step of ours makes. Counts are hard formulas; unsolved in brackets.

### 1. At-most-one constraints hidden by the encoding (23 [15]; the largest measured gain)

**What is there.** Rows against at-most-one constraints that are written with auxiliary variables (a
sequential counter, a split with one variable, commander pieces), through gates (two coverage
literals exclude each other because they force one option to two values), or as binary numbers.
`mchess`: 35% to 39% of the columns have auxiliary variables (44% on `php18`), and the generator adds
89 to 197 symmetry-breaking "not both" clauses between columns. `satch2ways16w`: 17 coverage rows
exclude each other in every configuration only through two to four steps of propagation over
two-literal clauses (`y1 → x`, `y2 → ¬x`), 17 rows for 16 configurations. `bphp_p23_h22`: 23 numbers
of 5 bits, all different, in 22 values. `sgen`: three partitions of the literals into sets of five,
whose cardinality constraints force exactly one true literal in each set.

**Why we stop.** The matching pass, the counting pass and the demand check read at-most-one
constraints only from two-literal clauses of the file, and the matching pass grows its columns
greedily from the literal with the most partners, so a symmetry-breaking pair can split a square's
column in two. The reader of cardinality constraints stores an at-most-one constraint read from a
counter as "at least n − 1 of the negations", which the demand check treats as a row, never as a
column.

**Ideas.**
1. *Exclusions implied by unit propagation, and columns as largest cliques (general; a reading step
   for passes we have).* For each literal of a row, set it and propagate over the clauses that are not
   rows; each other row literal that becomes false gives a RUP clause. (Through the rows,
   propagation finds long-range exclusions that spoil the cliques: with the rows the chessboard's
   cover is 183 columns for 162 rows, without them 160.) Cover the row literals with largest cliques
   first, then test Hall's condition as now. Toy: the worked example above. **Measured: 10 hard
   formulas refuted, 5 unsolved** (first table): with the 1,598,592 implied clauses appended to
   `satch2ways16w`, the matching pass refutes it in 14 s; on the chessboards appending is not enough
   (the pass's greedy columns again), but the rows with the implied clauses inside the largest
   cliques are refuted at the root by the counting pass (by the symmetry pass on `php18`). In a proof
   the implied clauses are RUP lines before the pass's own lines. Reach beyond these families is
   open: a census of group A on 24 formulas below 1.5M clauses (Break, ITC2021, timetables,
   lockcharts, pcmax, j3037, af-synthesis, planning, ctl, bp, and five controls with a model) found
   no other shortage, but it used exclusions within two steps over two-literal clauses and one greedy
   cover, and a greedy cover missed the chessboards' shortage.
2. *The reader's at-most-one constraints as columns (general).* Read back "at least n − 1 of the
   negations" as "at most one of the literals" and hand it to the matching and counting passes as a
   column, with the reader's proof. Toy: hole 2 above is read as "at least 2 of ¬p2, ¬q2, ¬r2", which is
   the column the toy needs, with no probing. Reach: the 8 chessboard and pigeonhole formulas as far
   as the reader takes their encodings (it reads 166 to 225 cardinality constraints on the
   chessboards); not tested.
3. *A tight Hall set makes every row exactly-one (general; an extension of the matching pass).* When k
   rows have exactly k columns between them, every model uses each of these columns for these rows:
   every other literal of those columns is false, and each row's literals exclude each other. Toy:
   three rows {a,c}, {b,e}, {d,f} that each need one true literal, under "at most 3 of the six
   true": a and c cannot both be true (the other two rows would need two more), so `(¬a ∨ ¬c)`.
   **Measured on `sgen`**: with the 720 and 1,040 implied pairs, the default finds the models of
   `sgen1` in 1.2 to 1.9 s (747 to 751 s as shipped) and of `sgen3` (never found by a default run) in
   36 to 70 s, at 3 of 3 seeds.
4. *Covering cliques chosen to minimise the bound, or the linear relaxation at the root (general; a
   change to the demand check, or a missing refutation pass).* A clique holds at most one vertex of an
   independent set, so a cover by c cliques bounds the set by c. Toy: six vertices with the triangles
   {1,2,3} and {4,5,6} and the edge {3,4}, and a cardinality constraint that asks for an independent
   set of 3: the greedy cover from the highest-degree vertex takes {3,4}, {1,2}, {5,6} (bound 3,
   nothing refuted); largest cliques first take {1,2,3}, {4,5,6} (bound 2 < 3). Measured by script on
   `dubois50-mis-99` and `urqh1c5x5-mis-103` (both unsolved): covers of 50 and 25 cliques against
   needs of 51 and 26; the linear relaxation over all maximal cliques gives 50.0 and 25.0; our demand
   check took 55 at-most-one constraints on `dubois` and found no shortage on `urqh` (why is not
   traced). Not run in the solver.
5. *Binary numbers read as one variable a value (general; a reader).* Define e(p, v) ↔ "the bits of p
   spell v", turn each clause "not both p = h and q = h" into `(¬e(p,h) ∨ ¬e(q,h))` (a RUP clause), and
   add "p takes some allowed value". Toy: three one-bit numbers, all different, in two values: the rows
   `(e(p,0) ∨ e(p,1))` and the columns "value 0", "value 1" give three rows on two columns.
   **Measured on `bphp_p23_h22`** (unsolved): the rewritten file is refuted in 0.9 s by the
   cutting-planes pass (the solver's word; our lex-leader option for rows, which is off, refutes it
   in 0.4 s). The same shape is in `SGI_..._log` (vertex images as 5 bits) and Picat's integers (PRP).
6. *Solve without the generator's ordering rules, then sort the model (general in form).* oddball's
   rule "balls in ascending order" makes the search several times to dozens of times longer on
   51-ball toys (3 of 3 models in 33 to 41 s without it, 2 of 3 in 147 and 853 s with it). It needs
   to know which clauses are the rules. Not run on the real files; the weighing-puzzle pass (off)
   builds these models already.

### 2. Complete bipartite and product blocks (7 [7])

**What is there.** A complete bipartite block is the set of clauses `(¬a ∨ ¬b)` for every a in A and b
in B; a product block the same over three sets. Goerdt's modified pigeonhole formulas (`reg-n`): every
two- and three-literal clause of the four files read lies in one block. `L2` has 3,306,240 clauses:
its two-literal clauses lie in 63 bipartite blocks (16 × 16 to 512 × 512), its three-literal clauses in
960 product blocks, and 1,024 positive column clauses and 3,840 long clauses complete it; `L3` has 13.2M clauses in 127 and 1,920 blocks.
The Velev pipelines (`15pipe`, `2dlx`) and `string_compare` have large blocks too.

**Why we stop.** Kissat's variable addition, the step that compresses such blocks, runs one round and
adds 9, 3 and 1 variables on `L2`, `L3`, `L4` within its effort (15 to 24 s). No reader of ours takes
the blocks, and above 10M clauses (`L3`, `L4`) the structure stage does not run at all.

**Ideas.**
1. *Write each block with new variables before the search (general; structured variable addition from
   twin classes).* A block A × B becomes `(¬a ∨ t)` for a in A and `(¬t ∨ ¬b)` for b in B; every model
   extends with t = "some a is true", and each old clause is a resolvent on t. Toy: A = {a1, a2}, B =
   {b1, b2, b3}: six clauses become five, `(¬a1 ∨ t) (¬a2 ∨ t) (¬t ∨ ¬b1) (¬t ∨ ¬b2) (¬t ∨ ¬b3)`, and
   `(¬a1 ∨ ¬b2)` is the resolvent of the first and the fourth. In `L2` a 512 × 512 block of 262,144
   clauses becomes 1,024. **Measured: the four `L2` and `L3` formulas refuted** (3.6 s and 11 s, 4,506
   to 16,743 conflicts). No default run of 2026-12-16 answered them; in the competitions 2 of 42
   solvers refuted `L2-Seed20` (3,463 s at best) and none the other three; `L3-Seed15`'s answer was
   unknown. The search can now decide "this half of the section is used", and the hierarchical
   pigeonhole argument is a short tree over those decisions. In a proof the new clauses are RAT steps
   on the new variables, then the old ones are deleted. SBVA, the published tool for this, adds 3
   variables to `L2` in its 200 s, and our default then gives no answer in the rest of 1,200 s (932 s
   of the solver's time): the blocks have to be read whole (twin classes: variables with equal partner
   sets, which `graphstats.py` finds in seconds), not grown greedily. `L4` (52.9M clauses) was not
   rewritten.
2. *Readers that run while the file is read, above the 10M-clause limit (general).* The twin test needs
   only the two-literal clauses, gates can be read by first literal, XOR parts by a hash. Reach: 49
   hard formulas above the limit (30 unsolved). Cost to be measured.

### 3. Cardinality constraints and weighted sums (37 [27])

**What is there.** Machine scheduling (`pcmax`: one weighted sum a machine, written as a decision
diagram), break scheduling (`Break`: "at most k breaks" as a pblib merge network), sports and school
timetables (totalizers, Sinz counters, "at least 2 of these 58"), MaxSAT problems at a bound
(`af-synthesis`: a budget over 505 to 1,301 literals), baseball lineups (Sinz counters in 7.1M
clauses).

**Why we stop.** Some networks are not read at all: the reader of cardinality constraints recovers
none on any of the six Break formulas (pblib), none on baseball, exam or sudoku (the reading stops at
its 100M-tick limit), and not the af-synthesis budget. Where the constraints are read, adding them up
does not refute (timetables: no Hall shortage, with exclusions within two steps and a greedy cover,
on the three of unknown answer), and the timetables'
models come from cardinality learning in Exact, which our engine in the search does not reproduce
(measured 2026-12-09).

**Ideas.**
1. *Read cardinality networks by what they do (general; a reader).* For an "at most k" network, set
   k + 1 inputs true and see a conflict by propagation, and set k true and see the other inputs forced
   false. Toy: inputs b1, b2, b3, outputs s1, s2, s3 with `(¬b1 ∨ s1) (¬b2 ∨ s1) (¬b3 ∨ s1) (¬b1 ∨ ¬b2 ∨
   s2) (¬b1 ∨ ¬b3 ∨ s2) (¬b2 ∨ ¬b3 ∨ s2) (¬b1 ∨ ¬b2 ∨ ¬b3 ∨ s3)` and `(¬s2)`: b1 and b2 true give s2 and a
   conflict, so the network says "at most one of b1, b2, b3", and b1 true forces ¬b2 and ¬b3. Measured
   on Break: the check reads the budget exactly ("at most 23 of 350": 24 true inputs conflict in 5 of
   5 samples, 23 in none); with the budget rewritten as a sequential counter our reader recovers it and
   the default still gives no answer in 900 s. Necessary for every step of ours that adds cardinality
   constraints up on these files, not enough. Reach 30 (Break 6, baseball 2, sudoku 5, exam 1,
   af-synthesis 6, PRP 10).
2. *The linear relaxation over the recovered weighted sums (general; a missing refutation pass, a
   large engine).* Toy: two machines with room 5, jobs of 4, 4 and 3: each machine's diagram forbids
   only pairs of jobs, while the relaxation adds the sums up, 4 + 4 + 3 = 11 > 10. CP-SAT decides two
   `pcmax` formulas only with its relaxation (README). Reach: pcmax 10, PRP 10, af-synthesis 6,
   j3037 1, and the clique relaxations of kind 1. Cheapest test: a script with scipy over what the
   readers recover.
3. *A core-guided lower bound against a budget (general; a missing refutation pass).* Find sets of
   budget literals that cannot all be false, relax each, add up. Toy: budget "at most 1 of e1..e4",
   clauses `(p ∨ e1) (¬p ∨ e2) (q ∨ e3) (¬q ∨ e4)`: assuming all e false, {e1, e2} and {e3, e4} are
   disjoint cores (sets of which one must be true), so at least 2 are true, more than 1. Measured: RC2
   (a core-guided MaxSAT solver) finds no optimum in 600 to 900 s on `Break_unsat_14_23` and two
   af-synthesis files. No support yet.
4. Measured and closed before: cardinality learning in the search (it loses the timetable models);
   cardinality constraints handed to a clause learner (no gain).

### 4. One cardinality constraint over parts or a small cut (11 [5])

**What is there.** Independent sets of code graphs: "at least K of the vertices, no edge with both
ends chosen" (256, 512 or 1,024 vertices). The `1-ET` and `1-TC` graphs fall into components (the
parts pass answers six since today). The Z-channel graph `1zc.512` is one component, but it is a path
of 10 layers by word weight, the cut between weights 4 and 5 holds 630 of its 6,912 edges, and
complementing every word maps one half onto the other. It also has at least 725,760 automorphisms
(every permutation of the 9 bits, and the complement), which the counter's clauses, written in one
vertex order, hide from our symmetry pass.

**Ideas.**
1. *The split bound: drop the clauses across a small cut and bound each side (general; a missing
   refutation pass, an extension of the parts pass).* Dropping clauses only adds models, so the bounds
   of the sides add up to a bound for the whole. Toy: the path a–b–c–d and "at least 3 of a, b, c, d";
   split {a, b} | {c, d} and drop the edge b–c: each side allows 1, the sum 2 < 3, refuted with no
   search. **Measured on the four `1-ZC-512` formulas** (no solver of 2024, main or parallel track,
   answered them): the lower half has no independent set of 34 (65 s) or 33 (466 s), so the graph has
   none of 67 or 65; with lex-leader clauses for the half's 8 bit transpositions it has none of 32 (19
   s; without them no answer in 900 s), so none of 63 or 64. The bound 62 equals the known optimum.
   The breadth-first layers from one vertex are the weights, so a pass finds this split without
   knowing the code, and the parts pass's proof needs no change (a bound for fewer clauses holds for
   more); the symmetry step for `K-63` and `K-64` would need VeriPB's dominance rule.
2. *Symmetry detection with the recovered cardinality constraint taken out (general).* Read the
   constraint, then look for symmetries of the rest that map its literal set to itself. Satsuma finds 6
   generators on the edge clauses in 0.01 s and none on the file. Measured: lex-leader clauses for 9
   generators on the whole `K-67` give no answer in 1,800 s; on the half, the clauses of its 8 bit
   transpositions turn a 900 s timeout into 19 s. Reach: 1-ZC 6, social golfer's context models 4, and
   any cardinality constraint written as a counter in one order (timetables).
3. *Dynamic programming along a narrow chain (general method, one formula here).* `bvsub_19952` is a
   chain of 19,958 slices (the 19,941 in the middle identical) with a boundary of 23 variables; a
   dynamic program over the boundary reaches a fixed point of 3,968 states after 13 slices and finds
   no model (a script, no proof).

### 5. Finite domains and table constraints (26 [17])

**What is there.** Exactly-one constraints with forbidden combinations: random constraint problems
with a planted model (`rbsat`, `frb`: model RB at the threshold; `connm`: 271 ternary Latin-square
constraints), lockcharts, knight's tours, subgraph isomorphism; one random circuit of table gates.

**Why we stop.** Random constraint problems are hard by design; root arc consistency removes no value
on any of the seven binary ones.

**Ideas, each measured without a gain, at one seed, or not run, as marked:** support clauses so that
unit propagation does arc consistency (rbsat, connm, SGI: no answer in 900 s); SBVA's compression of
forbidden pairs (rbsat: no answer in 900 s; the competition's SBVA-kissat took 269 s); a parity
reading of connm's Latin squares (the best split of the domains that a local search found fits 129
of 271 constraints); exact-cover search with the fewest candidates first (models of `sgen` in 1.5 and
58 s of Python; no cover of `x9` or `case6` in 290 s); swap moves in the walk for assignments (social
golfer; not run); keys of lockchart group 3 as one variable over the 41 legal words, with tables, in
CP-SAT (not run); the input enumeration started at once on the random circuit (a model in 63 s,
checked; by default it waits for a delay as long as its cost estimate, 32.6G ticks, more than the
30.1G of work the search used, and the search answers at 633 s).

### 6. Graph problems with no global structure found (52 [25])

**What is there.** Argumentation (24): random attack graphs where a stable extension is a kernel (an
independent set that attacks every other vertex); 17 of the 24 are one strongly connected component,
with no symmetry and no cardinality constraint. Hypergraph colourings of extremal combinatorics (van
der Waerden, Schur, Pythagorean triples, Folkman, L-shapes). Hamiltonian cycles with binary position
counters. Station repacking: a colouring with lists of channels.

**Ideas.** Cube-and-conquer, a lookahead solver that splits the formula into many partial assignments
handed to the clause learner (general, 38 formulas): a fixed-depth Python lookahead closes up to 19 of
64 branches on dense argumentation graphs, but leaves one cube with nearly all the hardness, and
refutes no cube of `VanDerWaerden_2-3-14_186` in 1,800 s, so it needs an adaptive cube generator.
More local search where no reader fires (general): kissat's walker first with 2,000 times its effort
finds `hgen`'s model in 23 s (1,357 to 1,407 s as shipped), and with 20 times its effort the model of
`Folkman-190` in 193 s (772 s); one seed each. A larger local-search share on the 400 formulas of 2025
gave +11 at seed 0 and −1 at seed 1 (2026-10-14), so more local search only where no reader fires. A
reduced formula for list colouring: remove the stations that can always take a channel last (600 of
1,455), solve the rest (380 s against 897 to 899 s), give the removed ones a channel; the extended
model satisfies every original clause (corrected 2026-12-21, see the follow-up's section 5; one run). A circuit constraint for "one cycle" (Hamiltonian, 4; not run).

### 7. Symmetry (15 [12]) and 8. orders and numbers (16 [9])

Social golfer: resolvable designs with very large symmetry (swap moves in a walk; a published schedule
mapped onto the file; neither run). Sudoku clue generation: the nine digits are interchangeable, and
value precedence ("the first occurrence of v comes before that of v + 1") keeps one of every 9!
assignments (not run). Kochen-Specker: graph generation with all vertex permutations as symmetries
(symmetry during the search, the parked line). Hypertree width: transitivity and fill-in clauses are
98% of 16.8M clauses; an order held natively, with a transitivity clause made only when the
assignment closes a cycle, would remove most of them (group A's estimate: about 0.3M clauses left,
with the split between transitivity and fill-in clauses not measured) and let the structure stage
run (not run). Bel's
Pyramid: closed in November.

### 9. Unrolled frames and chains (21 [10])

Mostly time: the competition's solvers also take 1,000 to 4,000 s on the planning refutations, and
the frame line (copying learned clauses across frames) is closed. One default costs one formula
(`FmlaImplyChain_3_7_7`, one round of variable addition; the owner: "Leave it"). Ideas not run: state
invariants computed once and copied to every frame (planning, close to the closed line); one
cardinality constraint a step over the change variables (reconf).

### 10. Gate circuits from model checking and software (37 [5])

**The hash tables: a schedule, not a missing reader.** Nine CBMC hash-table formulas of 57M to 96M
clauses (above the stage's limit). Our first round of variable elimination is due after about 28,700
conflicts on size 21, and the run needs 18,609: in 1,200 s it eliminates no variable at all. Kissat
1.0.3 eliminates from the start and refutes size 21 in 615 s. With kissat's initial fast variable
elimination switched on (off in kissat 4.0.4 and in ours; on in kissat 4.0.0) our default keeps 6% of
the variables after 43 s and refutes size 21 in 211 s; **the four that both default runs of
2026-12-16 leave unsolved are refuted in 239 to 388 s** (the fastest refutations by other default
runs took 1,658 to 1,841 s), and the five slow ones in 211 to 321 s (1,199 to 1,784 s as shipped); one run each at seed
0, no proof written (on size 10, 21.9M clauses and not a hard formula, the same path's proof passes
drat-trim). Toy: an XOR chain `x1 = a ⊕ b`, `x2 = x1 ⊕ c`, `x3 = x2 ⊕ d`, four clauses a gate;
eliminating x1 replaces the 8 clauses of the first two gates by the 8 clauses of `x2 = a ⊕ b ⊕ c`,
one variable fewer for every decision to propagate through. On size 21 the search makes 309 conflicts
a second after fast elimination (17,475 in 57 s of search) against 27 a second without it (24,057 in
890 s, in a run with congruence closure limited to one round). Congruence closure, the first suspect,
is not the cause (limited to one round on size 21, the run takes 1,231 s).

Other ideas of group C, not answered: symmetric learned clauses on the interchangeable rows the
symmetry pass detects (oski 8, aes, eqspct; ordering the rows saves 23% of the time on oski but
removes models elsewhere; not run); the control split's open cases kept in the case solver (oisc 3,
subrv 2: 4 to 12 open cases take 74% to 86% of the work); failed literals at decision levels 0 to 2,
as AMSAT does (trig 3, QICE, test_v7). **A measured negative:** the XOR systems of `spg` and `hhyp`
exceed the parity engine's size limit (on `g2-T93` the stage does not run), and all three peel to
nothing (removing, one at a time, a constraint with a variable that no other remaining constraint
holds leaves none), so Gaussian elimination has nothing to derive; the limit is not why we stop.

### 11. Word-level arithmetic and polynomials over GF(2) (40 [28])

**Tensor decompositions: a missing refutation pass by a rank bound.** `Nb44T6` and `Nb54T6` ask for a
decomposition of rank 6 of the polynomial product tensor (products of unknowns as AND gates under XOR
sums). The tensor's flattening has rank 87 and 107 (2n − 1 for n = 44 and 54), so no rank-6
decomposition exists. Toy (t = 1, two outputs): unknowns x1, x2 (products) and g1, g2; equations
x1·g1 = 1, x1·g2 = 0, x2·g1 = 0, x2·g2 = 1. From the first, x1 = g1 = 1; the second gives g2 = 0; the
fourth needs g2 = 1: a conflict. With t = 6 the smallest such core (49 equations, 7 × 7) gives no
answer in 300 s, but the triangle of every pair that reaches the outputs 0 to 6 (196 equations, 7,840
clauses) is refuted in 27 s (26 s for `Nb54T6`), its DRAT proof checked by drat-trim; it is a subset
of each formula, so both are refuted (CaDiCaL needs 1,204 s on the whole `Nb44T6`; ours gives no
answer in 1,800 s). A pass: read the decomposition, compute the rank of the target's flattening by
Gaussian elimination on a constant matrix, and when it exceeds t give the triangle core to a helper
solver. These two are the rank-6 refutations of the three tracks; group C lists four more of the same
shape in older tracks (`Nb51T6`, `Nb52T6`, `mp1-Nb6T06`, `mp1-Nb6T07`). The satisfiable `Nb13T165` has
a model built from schoolbook multiplication with four Karatsuba blocks (checked); a pass would not
find it.

**Floating-point and multiplier miters.** The `grs` miters compare a + b with b + a; their internal
signals correspond only under a case split on the exponents. Split, the two cases with different
exponents fall in 108 and 120 s; the equal-exponent case gives no answer in 450 s, and split again by
the mantissa order its parts fall in 236 and 279 s; the case a = b was not run. In all 743 s against
705 s for the plain run: no gain alone; conditional sweeping under the case is the next step. The
multiplier checks (`eqspct`, `mulhs016`, `gm16`) stop in the arithmetic pass's readers (signed partial
products; no two sides found); a case of `eqspct` with one operand fixed falls in 4 s, but the 16,384
cases would cost about 50 times the conflicts the plain search makes in 1,800 s (an extrapolation
from 4 cases). PRP (Picat's integers, 14M to 57M clauses): no step sees an integer; stable mode all
the time finds 6 of the 10 models (2026-12-08, the owner kept the default).

## The ideas in one table

Ordered by evidence, then by reach. "Reach" counts hard formulas of the 285 read (unsolved in
brackets). "General" means the idea names no family; its measured reach can still be one family.

| idea | kind | measured here | reach | general or specific | cheapest next step |
|---|---|---|---|---|---|
| exclusions implied by unit propagation, columns as largest cliques, for the matching and counting passes | 1 | 10 refuted (5 unsolved), all checked | 10 [5]; elsewhere open (the census of group A was greedy) | general; a reading step for passes we have | a census on the 1,146 formulas with largest-clique columns, and the cost of the probing |
| the split bound across a small cut (parts pass) | 4 | `K-65`, `K-67` refuted; `K-63`, `K-64` with a symmetry step | 4 [4]; wherever the parts pass finds one part and a layer cut is small | general; a missing refutation pass | a census of layer cuts under recovered cardinality constraints |
| blocks written with new variables, read as twin classes | 2 | 4 unsolved refuted, checked | 4 [4] (and `L4`); twin blocks of 20% or more on 46 | general | the reader's cost on the 1,146 formulas; `L4` read while streaming |
| initial fast variable elimination | 10 | 9 hash tables refuted (4 unsolved), one seed, no proof | 9 [4], perhaps `pj2002_k500` | general (a schedule); a default question | three seeds, then the three tracks under work limits |
| a rank bound for tensor-decomposition formulas | 11 | 2 unsolved refuted through a checked core | 2 [2] in the three tracks | general for decomposition formulas; a missing refutation pass | the core written by script for the older tracks' formulas |
| a tight Hall set makes rows exactly-one | 1 | 2 models (1 unsolved), 3 seeds | 2 [1] | general | a census of tight matchings |
| binary numbers read as one variable a value | 1 | 1 unsolved refuted (the solver's word) | 1 [1]; SGI log, PRP | general; a reader | a proof of the rewriting |
| clique covers or the linear relaxation at the root | 1, 3 | 2 unsolved bounded by a script | 2 [2]; with the weighted sums of pcmax, PRP, af-synthesis, j3037: 27 more | general; a missing refutation pass | a script: the LP over what the readers recover, on every formula where they recover something |
| more local search where no reader fires | 6 | 2 models, one seed | `hgen`, colourings: 13 | general | three seeds on the small formulas where no reader finds anything |
| the input enumeration started at once | 5 | 1 model | 1 (5 more of the family in other tracks) | general (a schedule) | the same switch on the family |
| dynamic programming along a narrow chain | 4 | 1 unsolved, by a script | 1 [1] | general method | a proof |
| a reduced formula for list colouring | 6 | the reduced formula solved in 380 s; the extended model checked (corrected 2026-12-21) | 1 (colouring, rbsat) | general | a paired repeat on the archived case, then three seeds |
| read cardinality networks by propagation | 3 | reads the Break budget; no answer | 30 | general; a reader | a census of networks our reader misses |
| a core-guided bound against a budget | 3 | RC2: no optimum in 600 to 900 s | 14 | general; a missing refutation pass | RC2 with its bound printed after each core |
| cube-and-conquer with an adaptive cube generator | 6 | fixed depth: one cube holds the hardness | 38 | general | march_cu's cubes through our incremental mode |
| decide on the exactly-one constraint with the fewest candidates left | 5, 6 | Algorithm X in Python: no cover in 290 s | 21 | general; never measured in the solver (`d96.14.4`) | the rule as a decision heuristic (needs solver code) |
| symmetry detection on recovered constraints; value precedence; symmetric learned clauses | 4, 7, 10 | lex-leader clauses of 9 generators on the whole 1-ZC formula: no answer | 10 + 8 + 10 | general | Satsuma's lex-leader output on the edge clauses; precedence on sudoku |
| a native order with lazy transitivity | 8 | not run | 2 (and clique-width, the context models) | general; an engine | the transitivity clauses a refuted sibling's proof uses |
| readers that run while the file is read, above 10M clauses | all | not run | 49 [30] | general | which readers can stream |
| conditional sweeping; multipliers against their word-level function | 11 | the case split alone: no gain | 17 [8] | general | the sweep census with the case fixed |

**Measured negative, not to be proposed again without a new reason:** support clauses (rbsat, connm,
SGI); SBVA's output for our solver (rbsat, `reg-n`); domains written as bits rewritten directly
(myciel6, SGI log); the Break budget read as a counter; RC2 on the budgets; lex-leader clauses on the
whole 1-ZC formula; ten times the cutting-planes pass's budget on `dubois` (still open); congruence
closure limited to one round on hash table 21; solving one copy of `vmpc_28` twice; the free-choice
walk on `TT7F`; a fixed-depth cube split; XOR systems over the engine's limit (they peel to nothing).

## What it means

1. **The general pattern is a reader that gives an existing argument the right constraints.** Of the
   five strongest findings, three are reading steps for passes we already have and already prove
   (implied exclusions for the matching and counting passes, blocks for the search, a split for the
   parts pass), one is a missing refutation pass with its own reader (the rank bound), and one is a
   schedule of kissat's. The three reading steps fit the owner's two conditions of 2026-12-08 in
   form: each does nothing where its structure is not found and sits in the structure stage's frame
   (read, then hand a certified argument a constraint); what each costs where it finds nothing is
   still to be measured. Fast elimination is a schedule outside the stage and changes every run.
2. **The measured reach is concentrated in crafted families** (chessboards, pigeonholes, covering
   arrays, Goerdt's formulas, code graphs, tensors). The form of each idea names no family; how far it
   reaches beyond them is a census question for each.
3. **Where no structure was found, the evidence points at search**: argumentation, random constraint
   problems and colourings have no global structure that our readers or the agents found. Two of the
   findings are about the search too: the hash tables run about five to seven times faster
   with elimination at the start, and `reg-n` needs a form in which its short refutation is reachable.

## Caveats

- One seed and short limits throughout (300 to 1,800 s); a model or refutation found once is a lead.
  The hash-table refutations with fast elimination are one run each, without a proof (the path's
  proof passes drat-trim on size 10, which is not hard), and a switch that fixes a family has lost on
  the whole track before (shrinking, variable addition): it has to be run on the three tracks before
  it is believed.
- The answers on rewritten files are answers about the original formulas only through the checks
  named in the first table. Not checked by a tool: the reading of the 1-ZC counter as "at least K", the
  symmetry-breaking step of `1-ZC-512-K-63` and `K-64`, the subset step of the two tensor cores, the
  decoding of `bphp`, the dynamic program of `bvsub`, the clique covers of the two `mis` formulas.
- The 23 cryptographic formulas were not read: the model's safeguards stopped that reading. They are
  in the table as "not read".
- The tags and the main kind of each formula are the readers' judgement, one formula at a time; the
  automatic tags of the profile are beside them in the table (`auto_tags`).
- The profile ran to 1,000 conflicts: "nothing read" means nothing at that point. 49 formulas above
  10M clauses get no reading from the stage at all.
- The 2026 holdout was not read.

## The decision asked

Which of these to build as options, each measured on the three tracks as usual (off by default until
the owner's word)? My recommendation, in this order:

1. **Exclusions implied by unit propagation, with columns as largest cliques, in the matching and
   counting passes** (10 hard formulas refuted, 5 unsolved, all checked; the proof is RUP lines before
   the passes' own). With it, the tight-Hall-set step (`sgen`) and a better clique cover in the demand
   check (the two `mis` formulas), which use the same columns.
2. **The split bound in the parts pass** (`1-ZC-512-K-65` and `K-67` with the parts pass's proof;
   `K-63` and `K-64` also need the half's symmetry broken, whose proof needs VeriPB's dominance rule).
3. **A twin-class block reader before variable addition** (the four `reg-n`; the proof is RAT steps).
4. **A measurement with no code: kissat's initial fast variable elimination (`--fastel=1`) at three
   seeds on the hash tables, then on the three tracks under work limits** (a change of a kissat
   default, the owner's call).

The rank-bound pass (two tensor formulas in the three tracks) and the linear relaxation over the
recovered weighted sums are the next candidates; the rest is in the table.

## Names

- Bead `SAT-playground-d96.46`. Default build `solver/13-j100-partson-snapshot` (5e4fc69f).
- `log/structmap-2026-12-20/`: `BRIEF.md`, `NOTES.md`, `hard.tsv`, `groups.tsv`, `runner.py`, `pre/`,
  `graphstats.py`, `gstats/`, `parse.py`, `structmap.tsv`, `tags.py`, `autotags.tsv`, `group-A.md` to
  `group-C.md` and `.tsv`, `work-A/` to `work-C/` (scripts, rewritten files, logs), `answered.tsv`,
  `merge.py`, `checks/` (`rupcheck.py`, `subsetcheck.py`, `extcheck.py`, `zccheck.py`,
  `regn_check.sh`, `results.txt`, `models.txt`, five of the eight projections; the other three are in
  `work-B2/aug/`), `review-r1.txt`,
  `review-r2.txt` (the two Codex runs that declined).
- `benchmarks/rl/structmap_2026-12-20.tsv`: one row a hard formula (hash, name, years, family, kind,
  group, tags, main kind, automatic tags, graph measures, the answer found here, how, how it is
  checked, a note).
