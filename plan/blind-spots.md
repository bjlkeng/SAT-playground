# Blind spots: the formulas we leave unsolved, beside the competition's solvers and the literature

December 17 to 19, 2026. Bead `SAT-playground-dhs`. No solver source and no
default changed. The 2026 holdout was not read.

## The question

Which formulas of the 2023, 2024 and 2025 main tracks does our default leave
unsolved, which of them do other solvers answer, and what do those solvers
(or published methods) do that we do not?

## The result

**104 formulas are hard for us. Sequential competition solvers answer 40 of
them. Where a cause could be pinned down it was not a technique we lack: it
was a default of kissat's or of ours that costs the formula. One new method
came out of the reading, and it settles five formulas.**

| Cause | Formulas | Evidence |
|---|---|---|
| Learned-clause shrinking | `15pipe_q0_k`, `grs-32-256`, `grs-48-256` (no model) | refuted with shrinking off at 3 of 3, 2 of 2 and 1 of 2 seeds; as shipped no answer (three seeds on the first, seed 0 on the others) |
| One round of variable addition (our setting since 2026-12-06) | `oddball_67`, `oddball_69` (models), `FmlaImplyChain_3_7_7` (no model): three formulas an earlier default answered | with kissat's setting: 3 of 3 and 2 of 3 seeds, and refuted; as shipped: 0 of 3, 1 of 3, no answer |
| Variable elimination | `6g_6color_366_050_04` (model) | elimination off: 3 of 5 seeds for us, 3 of 3 for the C kissat; on: 0 of 5 and 0 of 24 |
| One cardinality constraint over separate components (new) | five `1-ET` independent-set formulas | each component solved alone in seconds; the sums decide all five |
| An option of ours that is off | `bphp_p23_h22`; eight models; the weighing puzzles | row ordering; the search mode; the weighing-puzzle pass |

60 of the 104 have no answer from any sequential solver we ran or know of.

## What was done

1. Listed every formula that both default runs of 2026-12-16 leave unsolved
   at 1,800 s, and looked each one up in every result table of ours from
   before this work (`benchmarks/rl/`).
2. Joined the list to the competition's per-solver tables of 2023 and 2024.
   The 2025 competition published its solvers and no per-formula table.
3. Downloaded the competition's sequential solvers of the three years and ran
   them here: for each hard formula of 2023 and 2024 that some solver
   answered, its three fastest solvers (7,500 s); for the hard formulas of
   2025, six solvers of 2025 (5,000 s); for the hard formulas of 2023 and
   2024 that nobody answered in their year, two solvers of 2025 (5,000 s).
   These runs were planned from a first version of the list that held 120
   formulas (see the caveats), so they cover 39, 28 and 53 formulas where
   the hard set has 32, 20 and 52.
4. Two research agents read the competition's solver and benchmark
   descriptions and the wider literature
   (`log/blindspots-2026-12-17/descriptions.md`, `literature.md`).
5. Where the tables pointed at a cause, tested it with one change at a time:
   eight releases of kissat as shipped, and our default with one switch
   changed. A formula without a model was run at the seeds named. A formula
   with a model counts only when found at two seeds of three, beside the
   default at the same seeds.

## 1. What we leave unsolved

| | Formulas |
|---|---:|
| Distinct formulas in the three tracks (the holdout's left out) | 1,146 |
| No answer at 1,800 s in both default runs of 2026-12-16 | 171 |
| ... answered by a default of ours in some other run (5,000 s, another seed, a work limit, or another day's default) | 67 |
| ... answered only with a switch set | 16 |
| ... never answered in any recorded run | 88 |

The hard set is the last two rows: 104 formulas, 41 of 2023, 42 of 2024, 20
of 2025 and one that is in all three tracks. The benchmark database gives 31
as satisfiable, 37 as unsatisfiable and 36 as unknown. Largest families:
scheduling 16, argumentation 11, independent set 11, social golfer 10,
production planning 8.

Eight of the sixteen "switch" formulas are models found with the search
mode changed: stable mode alone 4, a 95% share of it 1, the mode selector
of 2026-12-14 (off by default) 3. (Stable mode is the search mode with
slow-changing decision scores and few restarts; the default alternates it
with focused mode.) The other eight: focused mode alone (`bvsub_19952`),
row ordering (`bphp_p23_h22`), the cutting-planes engine in the search
(`Break_18_32`, `dubois50.cnf.mis-99`), a variant of the control split
(`connm-ue-csp`), and three models that the switch screen of 2026-12-07
found with single kissat switches (`6g_6color_366_050_04`,
`ContextModel_output_6_4_6`, `TableSymModel_output_6_5_6`).

One formula of the hard set has an answer on record beyond 5,000 s: the
solver of September refuted `sudoku-N30-16` in a probe with a 7,200 s
budget, at about 6,600 s.

## 2. Which of them other solvers answer

| Hard formulas | Number | Answered by a sequential competition solver |
|---|---:|---:|
| 2023 and 2024, answered in their year's competition | 32 | 32 here too |
| 2023 and 2024, not answered in their year | 52 | 3, by a 2025 solver run here |
| 2025 (no public table) | 20 | 5, by at least one of six 2025 solvers run here |
| All | 104 | 40 |

**The competition's answers hold on this machine.** All 32 are answered here
by one of their three fastest solvers: 29 within 5,000 s and three later
(`grs-48-256` 5,164 s, `pcmax-m24` 5,404 s, `mchess22-mixed-25percent` 7,446 s
with 30 GB of memory). Over all 39 formulas run, 90 of 94 runs gave an
answer, in 0.85 of the competition's time at the median. Every model was
checked against its formula. A refutation is the solver's word here; the
competition checked its proof.

**The 2025 panel.** Of the 20, five are answered (3 models, 2
refutations): AE-Kissat-MAB answers 4, Kissat-public 2, hKis-sbva 2,
Kissat-CURE 2, CaDiCaL 1, Kissat-VSA 1. `sudoku-N30-16` is refuted by five
of the six. (Over all 28 formulas run, 13 are answered: 11, 7, 7, 6, 4, 3.)

**Two 2025 solvers on the 52 older formulas** find three models:
`PRP_100_550`, `Break_18_32`, `ITC2021_Early_10`.

## 3. Blind spots with a cause

### 3.1 Shrinking learned clauses

Shrinking replaces the literals of one decision level in a learned clause by
a single literal that implies them all.

Toy. Clauses C1 `(¬x ∨ a)`, C2 `(¬x ∨ b)`, C3 `(¬a ∨ ¬b ∨ ¬y ∨ c)`,
C4 `(¬a ∨ ¬b ∨ ¬y ∨ ¬c)`.

| Step | What happens |
|---|---|
| Decide `x` (level 1) | C1 forces `a`, C2 forces `b` |
| Decide `y` (level 2) | C3 forces `c`; C4 is falsified |
| Conflict analysis | C4 resolved with C3 on `c` gives the learned clause `(¬a ∨ ¬b ∨ ¬y)` |
| Shrinking | `a` and `b` are both of level 1 and both follow from `x`: the clause becomes `(¬x ∨ ¬y)` |

The shrunken clause is one literal shorter and says less. If `a` and `b`
later become true by other clauses while `x` is false, `(¬a ∨ ¬b ∨ ¬y)` forces
`¬y` and `(¬x ∨ ¬y)` forces nothing.

| Formula | As shipped | Shrinking off (`--shrink=0`) | Other single switches |
|---|---|---|---|
| `15pipe_q0_k` (a pipelined-processor check) | no answer at seeds 0, 1, 2 (2,000 to 2,500 s; 5,500 s at seed 0) | refuted at all three: 2,325, 2,046, 1,947 s | 13 tried, none |
| `grs-32-256` (floating-point addition commutes) | no answer at seed 0 in 5,500 s | refuted at seeds 0 and 1: 4,285, 4,186 s | 13 tried, none |
| `grs-48-256` | no answer at seed 0 in 5,500 s | refuted at seed 0 in 3,907 s, not at seed 1 in 5,000 s | not tried |

The releases of kissat fit this in part. Kissat 1.0.3 has no shrinking and
refutes `15pipe_q0_k` in 704 s (focused mode) and 1,180 s (default). The
releases of 2021, 2022, 3.0.0 and 3.1.0, which have it, give no answer in
2,000 s in either mode. The releases of 2024, 4.0.0 and 4.0.4 also have it
and refute the formula in focused mode only, in 1,965 to 2,527 s; 4.0.4
needs 1,399 s with shrinking off. On `grs-32-256` kissat 1.0.3 needs 3,523
s, the releases of 2024 and 4.0.0 about 3,750 s as shipped, and 4.0.4 gives
no answer in 4,500 s. So shrinking is not the whole difference between the
releases; it is the one switch of ours that gives the formulas back. In the
2023 competition 17 of the 18 solvers built on kissat 1.0.3 refuted
`15pipe_q0_k` and none built on kissat 3 or CaDiCaL.

Five steps that kissat 1.0.3 has and later releases dropped are not the
cause: a 2023 solver built on kissat 1.0.3 still refutes the formula in 624
to 695 s with ternary resolution, autarky reasoning, failed-literal
probing, on-the-fly hyper-binary resolution or XOR-gate elimination
switched off.

**Reach.** Shrinking off was tried on 32 other hard formulas known to have
no model (31 with 5,000 s, `Nb44T6` with 3,000 s) and refutes none. So it gains these three and, on
this evidence, nothing else in the hard set. Measured on 2026-12-02 on the
400 formulas of 2025 at 1,800 s, the switch loses overall: 686 solved runs
against 691.

### 3.2 One round of variable addition: three formulas an earlier default answered

Variable addition replaces a grid of clauses by fewer clauses over a new
variable: `(a ∨ c) (a ∨ d) (b ∨ c) (b ∨ d)` becomes
`(a ∨ x) (b ∨ x) (¬x ∨ c) (¬x ∨ d)`. Kissat repeats it after later
simplification rounds. Since 2026-12-06 our default runs it in the first
round only (`factoreffort` 0, kissat 50).

| Formula | As shipped | With kissat's setting (`--factorsize=5 --factoreffort=50`) |
|---|---|---|
| `oddball_67_5_tto_zp` (a weighing puzzle, has a model) | no model at seeds 0, 1, 2 in 5,000 s | a model at all three: 2,048, 1,439, 3,871 s |
| `oddball_69_5_tto_zp` | a model at one seed of three (4,374 s) | at two of three: 2,015, 272 s |
| `oddball_80_5_tto_zp` (in the hard set) | none at three seeds | none at three seeds |
| `FmlaImplyChain_3_7_7` (no model) | no answer in 5,500 s | refuted in 1,134 s |

The first, second and fourth are not in the hard set by the list's rule: a
default of an earlier day, which still had kissat's setting, answered each
(`oddball_67` on 2026-11-08 at one seed, `oddball_69` on 2026-11-24 at one
seed, `FmlaImplyChain_3_7_7` on 2026-11-30). Today's default does not, so
they are answers we had and lost.

On `oddball_67` the cause is this setting alone. With all our structure
passes off, or all our engines off, the default still finds no model at
three seeds; with every step of ours off it finds one at the same three
times as with the setting alone (2,018, 1,404, 3,848 s).

This is the cost side of a choice made on 2026-12-06 with the solved counts
level. What the one-round setting buys is unchanged: the three `mp1-Nb7`
models in 6 of 6 runs (kissat's setting: 4 of 6), and twelve `oski`
refutations whose proofs the checker finishes with it and does not finish
with kissat's.

### 3.3 Variable elimination hides a model

Bounded variable elimination removes a variable `x` by replacing the clauses
with `x` and with `¬x` by all their resolvents. `(x ∨ a) (x ∨ b) (¬x ∨ c)`
becomes `(a ∨ c) (b ∨ c)`. Every model of the result extends to `x`, so no
model is lost; what the search has to work with is different.

`6g_6color_366_050_04` (a graph colouring with a model; 20 of 42 solvers
found it in 2023, three found it here in 10 to 102 s):

| Solver | Elimination on | Elimination off (`--eliminate=0`) |
|---|---|---|
| Ours | 0 of 5 seeds (1,000 s), and in no earlier default run | 3 of 5 seeds: 745, 324, 953 s |
| C kissat 4.0.4 | 0 of 3 seeds | 3 of 3: 871, 413, 611 s |
| Seven earlier kissat releases as shipped | 0 of 21 runs | |

Why elimination costs this model was not looked into. The switch screen of
2026-12-07 had already listed `--eliminate=0` as a switch that finds this
model; it was not followed up then. An earlier finding is of the same kind:
on the `mp1-Nb7` formulas variable addition after elimination hides the
model.

**Reach.** Elimination off on 37 other formulas of the list with a known
model (seed 0, 1,800 s) finds four: `PRP_100_150`, `PRP_100_250`, `oddball_67`,
`SC25_Timetable_C_495`. All four are also found by the default at another
seed or by stable mode, so this is what any changed search gives on a set
picked for failing at seed 0. No reach beyond the one formula is shown.

### 3.4 One cardinality constraint over separate components

The `1-ET` formulas ask whether a graph has an independent set of exactly K
vertices: one clause per edge, one cardinality constraint over all vertices.

Toy. Two triangles `{a, b, c}` and `{d, e, f}` and "at least 3 of the six".
Each triangle allows one vertex, so at most 2 in all: no model. A clause
learner has to find that through the counter's auxiliary variables; per
triangle it is immediate.

The graph of `1-ET-256` falls into 9 components of at most 70 vertices and
that of `1-ET-512` into 10 of at most 126. Our solver, asked about each
component alone, finds its largest independent set in 0 to 12 s. The sums are
50 and 100, the published optima.

| Formula | Answer | Check |
|---|---|---|
| `1-ET-256-K-55` | no model (50 < 55) | with the component bounds appended, our cutting-planes pass refutes it in 7 s |
| `1-ET-512-K-96` | model | built from the components with exactly 96 vertices; 0 clauses violated |
| `1-ET-512-K-102` | no model (100 < 102) | the same pass, 25 s |
| `1-ET-512-K-110`, `K-120` | no model (100 < K) | by the sum; the pass runs into its work limit and the search gives no answer in 600 s |

The per-component bounds are our solver's word: no proof was written. The
six `1-ZC` formulas are one component each and are not reached. How many
other formulas have this shape was not counted.

### 3.5 Options of ours that are off

- **Row ordering** (`--structsymlex`): refutes `bphp_p23_h22` in 0.4 s. Left
  off on 2026-12-17 because it loses one model elsewhere.
- **The search mode** (stable mode alone, `--stable=2`; a 95% share of it;
  the mode selector): eight of the hard models (five production-planning
  formulas, `Schur_160_5_d34`, `pcmax-m15`, one weighing puzzle). The
  owner's standing word: no default change.
- **The weighing-puzzle pass** (`--structweigh`): builds a model for
  `oddball_80`, the one weighing formula in the hard set, and for
  `oddball_67` and `oddball_69`, in 5.6 to 7.8 s, each checked against its
  file (run on 2026-12-19). Off by the owner's choice of 2026-12-02.

## 4. What did not hold up

- **Random decision bursts on `Nb44T6`.** Kissat up to 3.0.0 refutes it in
  1,887 to 2,634 s and no release from 3.1.0 on does in 3,000 s. With the
  bursts off our solver refuted it once, at 2,973 s, and not at two more
  seeds in 4,000 s; the C kissat and the sibling `Nb54T6` gave nothing. The
  release boundary stands and its cause is not found.
- **Our own steps on the 2025 models that plain kissat finds.** With every
  step of ours off, our solver found five models at seed 0 that the default
  had missed: a lock chart, a timetable, a sports timetable and two weighing
  puzzles. The formulas had been picked because the default failed at
  seed 0. At fresh seeds the default finds the first three in 6 of 6 runs,
  so those were luck; the corrected list also shows earlier default runs
  that had found all three. The two weighing puzzles are the
  variable-addition setting (3.2).
- **The SBVA preprocessor by itself.** Its output does not help our solver
  or the C kissat on `pcmax-m35` (no model in 1,200 s). The competition's
  solver finds the model in 62 s with it and not without it. One seed.
- **`sudoku-N30-16`.** Kissat 4.0.2 refutes it at three seeds in about
  3,500 s; kissat 4.0.4, our default and our stock path give no answer in
  5,000 s at one, three and three seeds. Kissat 4.0.4 turned fast
  elimination off by default and delayed variable addition on large
  formulas. Fast elimination on (ours, 4,538 s) or the delay off (the C
  kissat, 4,760 s) each brought one run under the limit; both together did
  not. No single cause.
- **Social golfer.** 11 models in 90 runs of our solver over 15 switch
  settings and none stands out: about one run in eight finds a model.
- **Luck in the competition's table.** 8 of the 32 are models found by at
  most four solvers, none of them before 2,000 s.

## 5. What no sequential solver answers

60 hard formulas have no answer from the competition's tables, from the
solvers run here, or from the components of 3.4: argumentation 11,
scheduling 9, social golfer 7, independent set 6, 27 more in 22 families.
The database gives 6 as satisfiable, 23 as unsatisfiable and 31 as unknown.

For some the answer is known from outside SAT solving (the research agents'
reading, not checked here):

| Formulas | What is known |
|---|---|
| Four `1-ZC-512` (K 63 to 67) | the optimum is 62 by coding theory, so no model; the two `1-ZC-1024` are an open problem |
| Three `Break_unsat` | no model, by a theorem on the minimum number of breaks in a round robin |
| Seven social golfer | all have a model by the authors' statement |

Candidates from the literature for the rest, none run here:

- **Cube-and-conquer** (a lookahead solver splits the top of the search into
  many partial assignments and a clause learner refutes each): the known
  method for van der Waerden and Schur formulas; untried on the
  argumentation formulas, which have 400 to 900 arguments.
- **At-most-one constraints written with auxiliary variables**: detecting
  them would let our matching pass see the `mchess22-mixed` formulas. One
  2023 solver that adds propagation-redundant clauses refutes two of the
  three, in 5,383 and 7,446 s.
- **A bandit that picks between two decision heuristics at restarts** (the
  Kissat_MAB line; the 2025 winner is this plus three small heuristic
  changes): it is among the answering solvers on 22 of the 32 (13 models, 9
  refutations), and AE-Kissat-MAB answers 4 of the 20 hard formulas of 2025
  where Kissat-public answers 2. Whether the bandit is the cause was not
  tested.

## 6. Caveats

- One run a solver and formula in the competition's tables and in the
  verification; causes rest on the switch tests of section 3.
- A refutation by another solver was not proof-checked here, and the
  per-component bounds of 3.4 have no proof.
- The hard set is selected on our failures at seed 0, so any arm that
  changes the search looks better on it. Section 4 and the two "Reach"
  paragraphs name the leads this explains.
- The one-switch tests cover fourteen formulas; reach beyond them is what
  the two screens show.
- The first versions of the list read too few of our result tables and
  called sixteen formulas hard that a default run in another table had
  answered (120 formulas at first, then 113, 106 and now 104). The
  reviewing agent found the misses in two passes; the list now reads every
  result table from before this work, three of them by handlers for their
  own formats. The competition solvers' runs were planned from the first
  version and are reported for the corrected set. A table in a format the
  script does not know could still hide an answer.
- Limits: 16,000 MiB a process and a second try with 30,000 MiB after a
  memory death. `pj2002_k500` gave no answer from any 2025 solver under
  either.

## 7. What it says about the two hypotheses

The owner's two hypotheses for the unsolved formulas are a stronger theory,
and better search or technique.

- Of the 40 formulas other solvers answer, none needed a theory we lack.
  They are search and simplification effects: shrinking, elimination,
  variable addition, the search mode, and luck.
- The one new theory-like method is the component sum of 3.4.
- The 60 that nobody answers are where a stronger method is needed, and the
  literature offers splitting (cube-and-conquer) and constraint detection
  more than new search heuristics.

## Files

Scripts and raw rows are in `log/blindspots-2026-12-17/` (not in the
repository): `unsolved.py` (the list), `jobs.py`, `runner.py`, `analyse.py`
(the competition solvers' runs), `probe.py`, `mech_list.py`,
`probes_read.py` (the switch and release tests), `indset.py`,
`indset_solve.py`, `indset_whole.py` (3.4), `sbva_test.py`, and the two
research reports. Tables in `benchmarks/rl/`:

- `blindspots_unsolved_2026-12-17.tsv`: the 171 formulas with their level
  (`report_numbers.py` prints every count of this report from it).
- `blindspots_formulas_2026-12-17.tsv`, `blindspots_runs_2026-12-17.tsv`:
  the competition solvers here, by formula and by run.
- `blindspots_probes_2026-12-17.tsv`: every switch and release test.
- `blindspots_indset_2026-12-17.tsv`, `blindspots_sbva_2026-12-17.tsv`.

Our solver in every test is the frozen default build `e9f6ed87`. The
competition solvers are the binaries of the 2023 archive and builds from the
2024 and 2025 archives.
