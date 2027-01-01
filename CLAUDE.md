# CLAUDE.md — SAT-playground

What a coding agent needs to know before touching this repo: what we are
working on, how we measure it, and the rules to follow. It holds only what
you cannot work out by reading the code. Everything else is a pointer.

## How to explain

**Always use plain, precise language.** Short sentences. Call a thing by the
field's standard term and by no stand-in for it. When a term goes past an
introductory course on DPLL solvers, or is this project's own (PAR-2, tick,
inprocessing, epoch), define it once in a few words and move on. Say what
happened and what it means, not how clever the method was. This applies
everywhere: replies, commit messages, plan documents, READMEs, and code
comments.

**After every change, explain it with a small example, then give the results
in its terms.** The owner should never have to ask for this. When you report a
finished change, experiment or bead:
1. Say in plain words what the change does.
2. Walk through a small worked example, small enough to follow by hand: a toy
   formula, a few variables, one step of the method. Show what happens at each
   step, for example as a short table of what was tried and what came out.
3. Give the results tied back to that example: what each number means, where
   it won and where it lost, and why, in the example's terms. For example: in
   the toy lockchart one move changes one door; in the big lockcharts one move
   can change 190 locks, so the walk takes about 100 times longer per step.
4. Then the caveats, and what it means for the next step.

**Write that report for a reader who has taken an introduction to DPLL SAT
solvers and has not followed this project's work.** The owner set this level
on 2026-12-09: "Remember to be more precise in your language. Instead of
'note' just clause. Instead of the previous ELI instruction, now assume ELI
that I've taken an introduction to DPLL SAT solvers." It replaces the level
of 2026-11-23 (a bright 20-year-old who has never seen the project), under
which reports had drifted into everyday stand-ins for standard terms. Every
time you come back with a change, an experiment or a result:
- Start from the question: what we wanted to know or fix, and why, in one or
  two sentences.
- Use the standard term and never an everyday stand-in for it. What a solver
  derives at a conflict is a "learned clause", not a "note". The list below
  is my reading of what else that covers; only "note" is the owner's own
  example: a conflict is not a "dead end", a decision not a "guess", an
  auxiliary variable not "bookkeeping", a cardinality constraint not a
  "count", an at-most-one constraint not a "group", a pseudo-Boolean solver
  not a "sums solver", preprocessing not "the stage before the search".
- The reader knows CNF, literals, clauses, unit propagation, decisions,
  backtracking, conflicts and models: do not explain those. Anything past
  that (conflict analysis, restarts, phases, inprocessing, cardinality and
  pseudo-Boolean constraints, cutting planes, proof formats) gets its
  standard name and a definition of a few words the first time it comes up
  in a report.
- Say what was done as numbered steps, in the order it was done.
- A name of this project's own (a pass, an engine, an option) and any word
  coined while working is still said in standard terms each time it is
  used. Option names, file names, bead ids, review rounds and build hashes
  go in a line or two at the end.
- The worked example is a toy formula in SAT terms, a few variables and
  clauses followed by hand, not an everyday scene.
- Then the result as one sentence and a small table, what it means, the
  caveats, and the decision you need from the owner.

Sections of the solver README and paragraphs of this file written before
2026-12-09 use the stand-ins ("note", "dead end", "count", "group", "guess",
"bookkeeping", "reader", "the stage before the search"). Read them for their
facts and do not copy their wording.

## What this repo is

Boolean SAT solvers built iteratively in Rust, one directory per iteration,
all conforming to the SAT Competition solver interface. Iterations 01-12 are
finished history — read them only when a task actually points there. Current
work is **solver 13** and the RL scheduler on top of it.

## Current work

- **`solver/13-kissat-rs`** — faithful Rust reimplementation of kissat 4.0.4
  (reference: `benchmarks/reference-solvers/kissat-latest/`). All engines
  ported. Third paired 400-instance run (2026-09-06):
  **313 v 312 solved, PAR-2 0.9932x, both-solved wall geomean 0.9875x, zero
  contradictions** — i.e. at or slightly ahead of the C. With every
  default on (run S.8, 2026-10-20): **344 v 313 solved, PAR-2 0.708x, zero
  contradictions, every answer checked**. On the 2026 holdout (2026-11-12/13):
  **249 v 204**, zero contradictions. Details, log paths and residual
  families: `solver/13-kissat-rs/README.md` ("Where it stands").
  `solver/13-kissat-rs/CONVENTIONS.md` is **binding** for any port edit.
  Exact counter parity with the C was the port's acceptance criterion and is
  now a *starting point*, not a standing invariant — the RL scheduler changes
  the trajectory on purpose. `solver/13-kissat-rs/tools/parity.py` is still
  the tool to reach for when the stock path regresses unintentionally;
  it runs the solver with the structure passes and the parity engine off
  (`structsym` and `structparity` are on by default since 2026-10-10,
  `structcount` since 2026-10-13, `gauss` since 2026-10-18, `structarith`
  since 2026-10-20, `structsort` since 2026-10-27, `structdiv` since
  2026-10-28, `structdd` since 2026-10-31, `card` since 2026-11-02, `structpoints` since 2026-11-06, `freewalk` since 2026-11-12, `ctlsplit` (the control split, in two stages) since 2026-11-18, the two steps behind the arithmetic pass, `structarithunfuse` and `structkara`, since 2026-12-04, the pairing pass `structpair` since 2026-12-05, the count engine's read of counts as rows `carddemand` since 2026-12-06, the matching pass `structmatch` since 2026-12-07, the cutting-planes pass `structplanes` and the input enumeration `structenum` since 2026-12-11, wide gates `structenumwide` and subsumed XOR clauses `gausssubsumed` since 2026-12-14, the parts pass `structparts` since 2026-12-20, the five steps of 2026-12-21, `structexcl`, `factortwin`, `structpartscut`, `freewalkswap` and `carddemandcover`, since 2026-12-23, the four steps of 2026-12-24, `structrelax`, `structtensor`, `structpartsequiv` (with the split bound's limit `structpartscutticks` at 60,000,000K) and `freewalkrel` (with a budget of its own, `freewalkrelticks`), since 2026-12-24, the double-counting pass `structdouble` since 2026-12-26, the tight sets of the matching pass `structmatchtight` (option 1) since 2026-12-27, the units of their column clauses `structmatchlift` (option 2) and the cancellation pass `structcancel` since 2026-12-28, the third cover of the implied exclusions `structexclclique` since 2026-12-30; the divider pass asks one solver since 2026-11-18, `structdivassume`, which needs no stock option; solver README "The structure pass" and "The parity
  engine"), as do the test helpers. **One kissat option has a default
  that is not kissat's: since 2026-12-06 `factoreffort` is 0 (kissat: 50),
  so variable addition runs in its first round only, on clauses of kissat's
  size. The stock path therefore adds `--factoreffort=50`** (with
  `--factorsize=5`, which was the option that differed from 2026-12-04 to
  12-06 and stays in the lists for the builds of those days,
  `--structarithunfuse=0 --structkara=0`, `--structpair=0` since
  2026-12-05, `--carddemand=0` since 2026-12-06, `--structmatch=0`
  since 2026-12-07, `--structplanes=0 --structenum=0` since 2026-12-11,
  `--structenumwide=0 --gausssubsumed=0` since 2026-12-14,
  `--structparts=0` since 2026-12-20, `--structexcl=0 --factortwin=0
  --structpartscut=0 --freewalkswap=0 --carddemandcover=0` since
  2026-12-23, `--structrelax=0 --structtensor=0 --structpartsequiv=0
  --freewalkrel=0` since 2026-12-24, `--structdouble=0` since 2026-12-26, `--structmatchtight=0`
  since 2026-12-27, `--structmatchlift=0 --structcancel=0` since 2026-12-28, and `--structexclclique=0` since 2026-12-30). Keep
  those options in every stock list, including tests that turn one parent
  option back on. Search the tools for `--factorsize=5`.
- **Netlist recovery (epic `SAT-playground-skz`, 2026-10-19)** — the next
  line after the structure pass and the parity engine: recover gates,
  adder cells, words and arithmetic blocks from the CNF and feed them to
  certified reasoning backends (a linear pass for multiplier miters first,
  then counting, IC3 on de-unrolled BMC cells behind a probe). The ideas
  are in the epic's beads; the measured facts behind them in the solver
  README, "Next: netlist recovery". Work order: the recovery census
  (`skz.1`) and the certificate toy check (`skz.2`) first, no solver code.
- **General structure extraction (epic `SAT-playground-d96`, 2026-10-31)** —
  six lines, each measured before it is built. G.1, counts and alldifferent in
  the search (epic `SAT-playground-iin`, closed), is on by default since 2026-11-02
  (`card`, the owner's call):
  one engine (`src/card.rs`), readers for every count form and alldifferent
  variation with proofs (`src/cardread.rs`, `src/gridread.rs`) and effort
  guardrails. The 400-cell paired run (2026-11-02) solved 645 v 651 over two
  seeds; eight fresh seeds on the cells it changes, under a work budget, show that
  was luck (346 v 341). It is neutral in solved count and its read costs 0.3% of the
  work; results in the solver README, "Count and alldifferent lemmas", plan
  `plan/count-and-hall-lemmas-plan.md`. Tools: `tools/alldiff_census.py`, `tools/card_census.py`,
  `tools/hall_toy_proof.py`, `tools/card_toy_proof.py`, `tools/card_read_check.py`,
  `tools/grid_read_check.py`, `tools/card_fuzz.py`. G.2, replicating learned clauses
  across the frames of unrolled formulas (epic `SAT-playground-yv7`): the census is
  done (`yv7.1`, `tools/periodic_census.py`, `benchmarks/rl/periodic_2025.tsv`, solver
  README "Periodic structure"); 45 cells repeat at a frame shift, and the HWMCC `oski`
  and `g2` cells do not repeat at all. The measurement before building (`yv7.5`,
  `tools/relearn_census.py`, `benchmarks/rl/relearn_2025.tsv`, solver README
  "Re-learned lessons and when a copy is safe") found that copying could replace at
  most about 4% of the learned clauses on any cell; where lessons come back often (`pj`,
  `DLTM`, `intel047`) they lean on the start or the goal and are not safe to copy. The
  owner closed the unrolling line on 2026-11-03 (epic `yv7`, the decision-order line
  `d96.1` and the IC3 probe `skz.7` to `skz.9`). G.3, function recovery: the census
  (`i7h`, 2026-11-06, `tools/function_census.py`, `benchmarks/rl/functions_2025.tsv`,
  solver README "Function recovery: census") reads gates, cuts of up to six inputs and
  the observed words by what they compute. It names products and linear sums on 2025
  cells, but on the unsolved cells it finds no library function that lacks a backend
  (apart from two tiny copy networks). G.8, a
  search over the real choices (epic `d96.2`): the census (`d96.2.1`, 2026-11-07,
  `tools/free_census.py`, `benchmarks/rl/free_2025.tsv`, solver README "Free choices:
  census") gives every variable a role (choice, two-way definition, one-way helper,
  free) and checks the reading by simulation. It reads all 12 lockchart cells exactly
  as by hand. Oddball `tto` comes out as overlapping at-most-ones, not a few choices.
  The prototype walk (`d96.2.2`, 2026-11-08, `tools/free_walk.py` and the Rust walker
  `tools/free-walk`, `benchmarks/rl/free_walk_2025.tsv`, solver README "Free choices: the
  prototype search") searches over the choices only. On the 20 target cells over three
  seeds it finds a model in 21 of 60 runs (the shipped solver 14, kissat's long walk 17):
  every lockchart group 2 run, half the group 1 runs, nothing on oddball or `mp1`.
  The owner chose to build it, with where it runs, which cells get it and its share
  chosen by measurement on the 400 cells (`d96.2.3`). The reading is in the solver
  (`d96.2.4.1`, 2026-11-09, `src/freeread.rs`, `--freeread`, off by default; checked by
  `tools/free_read_check.py`, `benchmarks/rl/freeread_2025.tsv`, solver README "Free
  choices: the reading in the solver"): the census's counts on all 392 cells it reads; the
  other 8 are the cells the census read only in part. The walk is in the solver too
  (`d96.2.4.2`, 2026-11-09, `src/freewalk.rs`, `--freewalk`, off by default; solver README
  "Free choices: the walk in the solver"): the prototype's walk, step for step the same
  (`tools/free_walk_check.py`) and as fast, its work in the work clock, every model checked
  against the input. The 400-cell run (`d96.2.5`, 2026-11-12; solver README "Free
  choices: the 400-cell run") chose the walk first, the strict test (on 2025 it admits
  only the 12 lockchart cells) and 7.2G ticks: at fresh seeds 2 and 3 it solves 681 v
  673, wall PAR-2 0.957x, the whole gain lockchart (+9 −0); on the cells the test turns
  down, the search is off's, step for step. On by default since 2026-11-12, the
  owner's call (the stock path adds `--freewalk=0`). G.14, labels as
  choices (bead `d96.10`, 2026-11-21; solver README, "Labels as choices"):
  the free-choice tools read numbers stored as sorted bits as choices too
  (`tools/free_census.py --order`, `tools/free_walk.py --order`; nothing in
  them knows the puzzle). Four steps: order groups (a run of bits, its
  values the prefixes); what reads a number, asked of propagation (a
  placement comes out as the test "x = a and y = b and z = c"); clauses the
  numbers always satisfy, dropped; and one count for an exactly-one group
  of computed variables ("each cube at one position"). On `bp4_TCO_CSO_ZR`
  that leaves 57 labels, 84 counts and 551 clauses of 48,000 variables and
  750,000 clauses, and the walk does 14,300 steps a second. It fills the
  bare size-4 puzzle (`tools/pyramid_read.py bare 4`) on 16 of 16 seeds in
  2 to 49 s. **It finds no model on the ten pyramid cells that have one**:
  0 of 30 walks of 1,800 s, the solver 14 of 30 at the same seeds
  (`benchmarks/rl/label_walk_2025.tsv`). What stops it is the cells' `ZR`
  option, which fixes the outer ring of labels: with only the ring fixed, 0
  of 8 walks in 900 s, a search written for the puzzle alone does no better
  (0 of 8, 300 million steps each), and the solver itself drops from 5 to 8
  s to one model in three runs. A near-miss of the walk is not near a
  model (56 solver calls with 17 to 37 of its 57 labels kept: all
  refuted). Nothing to build, no decision asked. **Before a walk over a
  cell's choices is tried again, check whether the cell fixes or orders a
  part of them**: partial constructions help a solver that propagates and
  take away the room a local search needs (oddball said the same). Order
  groups are on 46 of the 400 cells (`benchmarks/rl/order_groups_2025.tsv`):
  pyramid 20, graceful production 7, sudoku 5, 14 more.
  G.15 to G.17, other ways to the pyramid's models (2026-11-22; beads
  `d96.12`, `d96.13`, `d96.14.2`; solver README, "Other ways to the pyramid's
  models"). The owner asked what else could use the reading; four ideas were
  measured with no solver code, and **none finds these models sooner than the
  solver's own search**. (1) The puzzle in its own terms on two constraint
  solvers (`tools/pyramid_cp.py`; CP-SAT and Choco in the venv
  `~/.cache/sat13-cpsat/venv`, made with `uv`; the model is checked against
  the cells both ways): 1 model in 90 runs of 1,800 s on the ten cells'
  option sets, where the solver finds one in 90 of 160; 1 in 37 searches with
  only the ring fixed, the solver 3 of 8; the bare puzzle falls to every
  method in seconds. CP-SAT turns the puzzle into clause learning on a clean
  encoding; Choco is matching reasoning for "all different" with the smallest
  domain decided first. (2) Every value of every label as a short question to
  one solver (`--inccnf=1`; `log/pyramid-cp-2026-11-22/shave.py`): 748 of
  12,159 questions fall at 200 conflicts, a plain run derives most of the
  same facts in its first 1%, and ten times the conflicts add 35 questions
  for a third to a half of a run's budget a cell. (3) The decision hook that
  exists (`--ctlfirst`, a list decided first): the label bits first find no
  model in 40 runs where the plain build finds 19. (4) Many short runs with
  fresh seeds are worse than one long run (0.48 for two halves against 0.56).
  **Stop looking for these models with another search**: a cell that fixes a
  part of its choices is hard for every search we have. The owner asked for
  an epic on guidance hooks (`d96.14`, seven steps). What is known for it: a
  fixed decision order has lost on the oisc control word and on the pyramid's
  labels, so guidance has to be a preference the conflicts can override; and
  **a hook has to follow the solver's renaming**: before the search the
  solver merges every placement variable into an equal variable under
  another name (and has fixed 244 of the 444 listed ones after 1,000
  conflicts), and `--ctlfirst` skips a replaced variable, so a list of
  placements made no decision at all. Count what the solver decides on and
  what it keeps (`d96.14.1`) before building.
  G.17.1, what the solver decides on, by role (2026-11-22; bead `d96.14.1`;
  solver README, "What the solver decides on, by role"). A counter in the
  solver, off by default and with no effect on the search (`--rolecount=1`,
  the roles from the file named by `SAT_ROLE_FILE`; `src/roles.rs`;
  `tools/role_file.py` writes the file from the free-choice reading,
  `tools/role_count.py` makes the tables and the same-search check;
  `benchmarks/rl/decision_roles_2025.tsv` and `..._hold.tsv`). It counts the
  decisions by the role of the decided variable, the value they try, what
  stands on the trail, and what became of each role's variables, and it
  follows a variable the solver replaces by an equal one. On 42 cells, two
  seeds, 30G of work, the walk and the split off (the same search with the
  count on, 42 of 42 cells): **the solver already decides on the variables
  that nothing computes** (the reading's choices, free variables, bits of
  numbers): their share of the decisions is above their share of the
  variables on 41 of 42 cells. Pyramid label bits are 0.8% of what the solver
  holds and get 19% of the decisions and 43% of those in the first ten levels;
  lockchart choices of groups 2 and 3 are 6 to 10% and get 30 to 41%. The
  exception by family is oisc: the control word gets 71 to 314 of a million
  decisions (the split, on by default, does the guiding there). **What is
  left for a hook is the value and the renaming.** A decision on a member of
  an exactly-one group mostly says "not this one" (12% of the decisions on a
  pyramid placement try true, 4 to 16% on the choices of vmpc, oddball, ET and
  timetable). And a list of variable numbers goes stale: no pyramid placement
  is held under its own number even at the first decision, a third of the
  label bits are eliminated by the end of a run, and 4 to 8 of an oisc control
  word's 11 to 15 bits are replaced by an equal variable. On the size-4
  pyramid cells 42 to 53% of the variables the solver holds are ones it made
  itself (`factor`); they take 15% of the decisions, and 80% on `case6`.
  **Before building a hook for a family, run this count on it** (a role file
  takes seconds to minutes, a run is the usual run), and try a value
  preference first with the switch that exists (`--forcephase=1` with
  `--phase`). The role file is an input: the solver reads it before it opens
  any file to write and refuses one that is a file of its own; `run.sh` with
  an output directory does not run with a role file named.
  G.17.9, nudges toward the real unknowns (2026-11-23/24; bead `d96.14.9`;
  solver README, "Nudges toward the real unknowns"). The owner asked whether
  pushing the solver's guesses toward the variables nothing computes (the
  real unknowns) makes it solve more. Nine nudges as options of one module
  (`src/guide.rs`, `--guide=1` with a role file, **all off by default**):
  a lean in the scores and the queue (`guidebump`, `guidefront`,
  `guidewindow`), credit for the causes of a conflict (`guidecause`), a first
  order (`guideinit`), a head start after restarts (`guiderestart`), no
  elimination (`guideprotect`), random bursts (`guiderandec`), the local
  search (`guidewarm`, `guidewalk`) and a preferred value (`guidephase`).
  5,286 runs on 106 cells of 2025 at fresh seeds under work limits, every
  model checked (`benchmarks/rl/guide_nudges_2025.tsv`,
  `tools/guide_report.py`). **One nudge gains a little: the mild lean with
  the solver's own variables preferred too** (`SAT_GUIDE_ROLES=...,new`
  with `--guidebump=200 --guidefront=1`): 527 solved runs against 501 of 704
  (range for luck +12 to +43), and 261 against 252 on the seeds queued after
  it was picked (0 to +18). By family it runs from 0.65 of the work to 1.34
  (pyramid 0.82, break scheduling 1.34). The lean as first built, real
  unknowns only, lost 31 of 280 runs: it pushed the solver's own `factor`
  variables down with the bookkeeping, and on `case` cells those take 75% of
  the decisions. **A nudge toward listed variables must never lower the
  variables the solver makes itself.** Level with the plain solver: random
  bursts, the local search, no elimination, the first order. Worse: the head
  start (8 runs behind its own control) and every preferred value (the
  solver's own always-true or always-false switch loses a third of the
  solves). **An arm picked from its first seeds needs fresh seeds before a
  claim**: the gain was +13 of 280 where the arm was picked and +3 of 280 on
  the next four seeds.
  G.17.6, the lean with the solver's own list, on the 400 cells
  (2026-11-24/25; beads `d96.14.6`, `d96.14.5`; solver README, "The refined
  lean with the solver's own list, on the 400 cells"). `--roleread=1` (**off
  by default**) takes the list from the solver's own free-choice reading
  instead of a role file: the members of pick-one choices, the free variables
  and the solver's own variables are preferred. Its list is the role file's
  on 82 of the 106 cells of the experiment (pyramid and oisc differ). **On
  the 400 cells the lean loses**: 666 solved runs against 689 of 800 at seeds
  2 and 3 (range for luck −40 to −7), work PAR-2 1.16; on eight fresh seeds
  under work limits on the 41 cells that changed sides, 161 against 218 of
  328 (−94 to −21). The loss is on the cells whose only real unknowns are
  free inputs (168 cells, 281 v 304; the HWMCC `oski` cells 16 v 24, and 34
  v 56 on the fresh seeds). With pick-one choices it is level at two seeds,
  and the pyramid's two-seed gain (31 v 28 of 40) does not hold (25 v 32 of
  56). The 106 cells of the experiment: 154 v 154. **Never lean toward free
  inputs alone.** **The owner closed the nudging line on 2026-11-25** (a dead
  end): every nudge stays off, the code stays as options, and the epics
  `d96.14` (guidance hooks) and `d96.15` (nudges from the other readings:
  numbers, counts, circuits, parity, frames) are closed. The leans of
  `d96.15` and the rule "the count with the fewest candidates left decides
  next" (`d96.14.4`) were **never measured**: treat them as untried, not as
  refuted.
- **Memory-outs under the 16 GB cap (epic `SAT-playground-qu3`, 2026-11-25/26)** —
  two cells of 2025 die on memory in every run, and the owner asked to try to
  fix them (solver README, "Memory: the two formulas that die on the 16 GB
  limit"). **No formula is gained under the cap.** `17.normalised` (117.3M
  variables, 315.6M clauses) cannot load: the per-variable tables are 101
  bytes a variable (11.0 GiB) and its clauses and watches 6.0 GiB with no
  waste at all, about 17 GiB against a limit of 15.63 GiB (the harness's
  16,000 MiB; `tools/as_baseline.py` sets 16 GiB). **With 30 GB, the
  competition's limit, it is solved in 177 s** with no conflict, like its
  eleven siblings, the model checked, peak 24.5 GiB of address space (one
  run, on the owner's go of 2026-11-26 for the two formulas).
  `pj2002_k500` died in the congruence pass (its gate list doubling from 1.5
  to 3 GiB). Under 16 GB it no longer does, and stays unsolved (6,713
  conflicts in 30 minutes; its solved siblings need 20K to 230K). With 30 GB
  the pass runs (17.1M of 44.9M variables merged), the run makes 30,152
  conflicts in 20 minutes, and then it dies in variable elimination: the
  clause store doubling from 8 to 16 GiB with 23.5 GiB in use (bead `qu3.4`,
  not built then; built on 2026-11-28, next paragraph). **The owner decided
  on 2026-11-27: runs keep 16 GB, and a run that dies on memory gets one
  more try with 30 GB (the harness does it, "Benchmarking operations"); and
  no simplification step may cost a run its life on memory.**
  Built: `src/room.rs` (not in kissat). The limit is the process's
  address-space limit (`RLIMIT_AS`, what the harness's `--mem-mb` sets) or
  the new option `--memlimit` (MB, for a limit the solver cannot see); in use
  is `VmSize`; a sixteenth of the limit is kept free. The congruence pass
  asks it: before it starts for everything that grows with the formula,
  while it runs for what grows with its gates (the gate list, the hash table,
  the gates' small buffers; the gates may only have what lies above the room
  of the first question), and before the clauses get their watches back.
  Refused, it does not start, or ends at once and keeps what it merged, and
  stays off for the run (`c room refused=... congruence=off ...` at the
  exit; `--memwhole=0` asks only as the tables grow, for tests). A run that
  is not near its limit is the old run step for step: under work budgets
  the old build and the new give 400 of 400 cells identical in every exact
  field, and 100 of 100 on the stock path. On the clock (old, old again,
  new; 1,800 s) 344, 344 and 342 are solved: the same search on every cell
  both solve, and the two cells lost are solves in the last 2% of the time
  limit. The new build is half a percent slower at the same work by where
  its code landed: the same instructions, 0.7% more clock ticks, and equal
  clock ticks when both builds have the jump switch. (That is the build that
  was timed, `2d9dce07`. The committed one, `961d5dc6`, has three more
  changes from the review that act only after a refusal; the same-search
  check was repeated for it, and its code lands level with the old
  build's. In its own run on the clock it solved 343, and the old build,
  twice in that run, 344 and 342: the old build against itself lost the
  same two cells.) **A run on the clock can lose a cell or two to a rebuild
  alone, or to nothing at all. For a change that is meant to
  leave the search alone, the evidence is the same-search check, the
  instruction counts (`tools/as_counters.py`) and the two builds with the
  jump switch, not the solved count of one clock run.** Cells that read
  gigabytes can take several times as long in one arm of a 32-job run with
  the same work (`5.normalised`: 57 s and 307 s); rerun them old against new
  on a quiet host before reading anything into it. (At that commit only this
  pass asked; since 2026-11-28 every step does, next paragraph.) Rules learned (eleven
  review rounds; seven built a formula for a place that did not ask yet or
  that took room promised to another, two found a loop that went on after
  the refusal): **a pass that asks for memory has to ask before it starts for what
  grows with the formula, and as it grows for what grows with its own
  findings (they can be the square of the formula), in every step, on top
  of the room of the first question and never out of it, and end
  every loop at once when refused (count what is still asked for after the
  stop and make the tests fail on it: the exit line's `late` field); the
  limit is the process's, helper solvers included, and is set right after
  the options are parsed; test it under real address-space limits swept
  megabyte by megabyte against the run without the pass** (`tests/room.rs`;
  a sweep in steps of 4 MB missed a window of 2 MB). An estimate that is too generous
  refuses passes that fit: before a 400-cell run, run the largest working
  cell near the limit (`oisc-subrv-and-nested-15`, peak 11.91 GiB) old
  against new. While a formula is read the solver holds about 1.4 times what
  the formula needs (doubling tables, and holes the watch lists leave as
  they grow: 1.7 entries held for each one in use). **Three tools set three
  limits for "16 GB"** (the harness 16,000 MiB, `as_baseline.py` 16 GiB, the
  probe 16,000,000 KB): read the limit off the tool before quoting it.
  Tools: `log/memory-2026-11-25/probe.py` (memory over time under a limit),
  `check_model.py` (a model against a formula too large for
  `tools/verify_sat.py`), `proof_check.py` (a proof through a stopped pass),
  `run400.sh`, `after400.sh`.
  **No step may cost a run its life (2026-11-28, bead `qu3.4`; solver
  README, "Memory: no step may cost a run its life").** Measured first: when
  `pj2002_k500` died with 30 GB, 93% of its 8 GiB clause store was clauses
  that elimination had removed already (they stay as garbage until the
  round's end) and 65% of the 8 GiB watch store was holes. Built in
  `src/room.rs`: a store that cannot double takes a sixteenth more, then only
  what is needed, out of the reserve (`target`, `make_room`); the process's
  allocator is the system's with a look at the address space every so often
  and a line that names the running step when an allocation fails
  (`c room-failed step=...`); every step that can be dropped says when it
  begins and ends (`enter`, `leave`), stops through kissat's own stop poll
  when a question about memory was answered "no", and is then off for the
  run; elimination first sweeps its garbage out (once an eighth of the store
  is garbage) and compacts the watch store (once a round), and stops only
  when neither helps; the search's own housekeeping does without its tables
  (`spare`); our own passes ask before they start and are told to stop
  through their stop flag (`pass`); a helper solver is not made without room
  (`helper`) and ends at a "no". With 30 GB `pj2002_k500` now runs its 5,000
  s (405,480 conflicts, 24.2M variables eliminated) and is still unsolved.
  **Rules: a new step, pass or helper solver goes through `room` (`enter`
  and `leave`, `pass`, `helper`), and a table of it that grows with what it
  finds through `make_room`. Measure where the memory is before building
  (`SAT_ROOM_TRACE=1`): what mattered here was the sweep, not the stop. Test
  under real limits a megabyte apart, on the shipped defaults too
  (`tests/room_steps.rs`): the sweeps found five bugs the first version had.
  A store that grew by less than a doubling holds no power of two, so every
  place that assumes one (kissat's shrink) has to be checked. Compacting the
  watch store takes away the spare room at the end of every list, so doing
  it whenever half is holes thrashes (332 compactions for 49,000
  variables).** What still dies: reading the formula, and the search itself.
  Far from a limit the search is the old one: under work budgets 399 of the
  400 cells are identical to the build before in every exact field (the one
  is `17.normalised`, which cannot be read under 16 GiB), and 100 of 100 on
  the stock path; `oisc-subrv-and-nested-15`, the largest cell that works
  near the limit, does the same work to the tick. With 30 GB `17.normalised`
  is solved in 191 s, the model checked.
  On the clock (2026-11-29; old, old again, new; 1,800 s): 344, 345 and 344
  solved, no contradiction; the new build's 344 are the old build's, each
  with the same search; the typical cell takes 0.4% longer (the old build
  against itself: 0.1% less); `17.normalised` dies under 16,000 MiB in every
  arm and is solved on its second try (219 to 251 s). **Right at the limit a
  run can differ from one time to the next.** With the old build
  `oisc-subrv-and-nested-15` did 16.0G ticks in three of six runs and 18.3G
  to 18.8G in the other three (its control split asks 136 cases for 128,
  and late in the run a question is refused); the new build did 16.0G in
  five of five. What makes the old build's runs part was not found (bead
  `qu3.7`). Before reading a difference on that cell into a change, run it
  three times a build. Peak-memory notes of the same-search tool on small
  cells (bead `qu3.6`, closed): for under half a second in the stage before
  the search there can be a second block the size of the formula's literals
  (89 MB on `oddball_112_5_ttf`), and whether there is depends on how the
  solver is started (a work budget set or not), not on the guard: look at a
  plain run before filing one.
  At the same work the guard costs about four tenths of a percent of the time
  (clock ticks 1.0026 to 1.0058 with the jump switch on both builds; 0.2 to
  0.7% more instructions, most of them moves the compiler put into the
  unchanged propagation loop). One build before the final one ran up to 1.2%
  *fewer* instructions and took 0.6 to 1.3% *more* clock ticks: the slow path
  of a watch-list push had become a function that was handed the loop's
  cursor, and a value whose address is given away lives in memory, so every
  push read and wrote it there. **Fewer instructions is not faster: for a
  change near the propagation loop, read the clock ticks of old and new built
  with the jump switch, and never hand a hot loop's local state to a function
  that is not inlined.**
- **The 2024 main track (bead `SAT-playground-dub`, 2026-11-30)** — the owner
  asked which kinds of formula are left and what to work on next (solver
  README, "The 2024 main track: what carries over, what is left, and what to
  work on next"). The shipped solver beside the stock path on 381 of the
  track's 400 formulas (the other 19 are in the 2026 holdout and are never
  read; `tools/track_report.py suite`), 1,800 s, seed 0: **313 v 285 solved**,
  +31 −3, no contradiction. 28 of the 31 gains are formulas a pass or engine
  settles (symmetry 8, the parity engine 7, the parity pass 6, the arithmetic
  pass 4, counting 2, the split 1), so the gain of the passes is not a fit to
  2025. The competition's own results are public, every solver's time on
  every formula (`tools/track_report.py fetch`; 14 solvers, 5,000 s): its
  winner solved 296 of the 381, and our default solves 9 that none of the 14
  did. What is left on 2024 (68) and on 2025 (56) is in eleven classes by
  name (`tools/track_report.py classes`,
  `benchmarks/rl/unsolved_classes_2024_2025.tsv`; every 2024 formula in
  `benchmarks/rl/track_2024.tsv`): a model exists and is not found (9 and
  23), scheduling written with counts (20 and 7), crafted or puzzle formulas
  without a model (9 and 9), independent sets (9 and 2), argumentation (3 and
  6), polynomial multiplication (3 and 2), bit-vector arithmetic, model
  checking, multiplier checks with a Karatsuba side (4 on 2024), planning.
  **One thing found is in our own defaults**: on the three satisfiable
  `mp1-Nb7` polynomial-multiplication formulas the shipped solver finds a
  model in 3 of 9 runs, and in 9 of 9 with variable addition off
  (`--factor=0`) or with variable elimination off; the two steps together
  hide the model. It does nothing for the family's formulas without a model.
  That switch was then run on the 400 formulas of 2025 and loses (next
  paragraph); **no default is changed**.
  Proposed next, each with a first step that needs no solver code: that
  interaction (bead `cr6`); weighted sums written as decision diagrams (the
  machine-scheduling formulas, bead `d96.16`); the weighing-puzzle decode
  (bead `d96.7`); a Karatsuba side for the arithmetic pass (bead `skz.28`).
  The owner chose all four on 2026-11-30 (next paragraph).
  Rules: **when many competition solvers solve a formula in seconds and we
  do not, screen our own switches one at a time at three seeds before
  looking for a new method** (an hour found this one); **before reading a
  timeout on a satisfiable formula as a class, run two more seeds** (5 of 22
  such formulas of 2024 fell at a fresh seed with nothing changed; none of
  the 12 scheduling ones did); the 2024 track is a second suite to look at
  and is not a holdout (the split was tried on its oisc formulas in
  November).
- **Four lines after the 2024 analysis (epic `SAT-playground-ayv`, 2026-11-30 to
  12-02)** — the owner chose all four proposed lines, each on its own, and
  then a review of what to turn on. **On by default since 2026-12-04, the
  owner's call after the confirming run (below): the two arithmetic steps
  of line 4 (`structkara`, `structarithunfuse`) and variable addition on
  two-literal clauses only (`factorsize` 2). On by default since 2026-12-05,
  the owner's call after its run on both tracks: the pairing pass
  (`structpair`). The weighing-puzzle pass is off.** The solver README sections are named below.
  (1) *Variable addition* (bead `cr6`; "Variable addition after elimination
  hides a model"). Off everywhere it loses: 680 solved runs against 691 on
  the 400 formulas at seeds 2 and 3 (`case` 18 against 24). The harm on the
  three `mp1-Nb7` formulas comes from the later rounds of addition, those
  after an elimination, and the C kissat does the same. Two milder settings
  keep those formulas (9 of 9 runs, shipped 2 of 9) and lose nothing
  overall: one round only (`--factoreffort=0`) 692, two-literal clauses only
  (`--factorsize=2`) 697. Six of 800 is inside what luck gives; the pyramid
  formulas gain in all three variants (33, 34 and 33 solved runs of 40
  against 28). Candidate for the confirming run: `--factorsize=2`.
  (2) *Weighted sums written as decision diagrams* (bead `d96.16`; "Weighted
  sums written as decision diagrams: the first step"; `tools/wsum_read.py`).
  The 15 machine-scheduling files of 2024 are read back exactly; 2025 has
  none. A constraint solver's schedules are refused by the files' own
  pruning rules, and the bare problems are hard for it too. **A diagram
  written as "from a reached node go here" clauses does not propagate its
  sum**: with jobs placed in any order unit propagation misses 73% of what
  the sum rules out, and nothing in the diagram's own order. Adding the
  implied pairs, or deciding in the diagram's order, does not solve more (21
  and 19 of 45 runs against 19). A model-only fill search finds models for 3
  of the 8 unsolved ones: not built, the owner's call.
  (3) *The weighing puzzle* (bead `d96.7`; "The weighing puzzle read back",
  "The weighing-puzzle pass"; `--structweigh=1`, `src/structweigh.rs`, **off
  by default**). It builds a model without a search for the ten oddball
  formulas that have one, in 1.6 to 9.6 s, every model verified (seven are
  unsolved today), and stops at its first test with no work on any other
  formula. The search switch `--shrink=0` also finds most of them (20 of 27
  runs in 600 s against 2) and loses on the 400 formulas (686 against 691:
  oddball +12, the rest -17), so it is not proposed. Tools:
  `tools/oddball_read.py`, `tools/oddball_odd_proof.py` (the ten formulas
  without a model have an odd-count proof VeriPB accepts; not in the solver).
  (4) *A Karatsuba side for the arithmetic pass* (bead `skz.28`; "A Karatsuba
  side for the arithmetic pass, and two half adders read as one";
  `--structkara=1`, `src/structkara.rs`, and `--structarithunfuse=1`, **both
  on by default since 2026-12-04**). The nine Karatsuba multiplier checks of the 2024 track
  (four solved by no main-track solver of the competition) and two 11x10
  checks are refuted in under half a second, every proof through the gate.
  Tool: `tools/karatsuba_toy.py`.
  Rules: **a claim written into a brief is a claim to measure** (the brief
  said a diagram propagates its sum fully; the review's counterexample
  overturned it); **a switch that fixes a family at three seeds is run on
  the 400 formulas before it is believed** (variable addition off and
  shrinking off both looked like fixes and both lose); **a run of candidate
  settings may reuse the shipped arms of an earlier run only with the same
  build, seeds, limit, harness and load, and has to say so**; **never write
  "every answer checked" for a harness run: give the finished and the
  unfinished checks**; under a usage limit, keep the machine fed from
  chained systemd units, schedule a wake-up after each reset, and give work
  to a fresh agent with a short brief (an agent that inherits the whole
  conversation costs several times as much). The same-search check
  of commit `4c98cfa` on the 400 formulas of 2025 (2026-12-02; README, "The
  weighing-puzzle pass", "The same-search check"): with the three options
  off 400 of 400 are identical to the build before in every exact field;
  with them on 31 differ, the eleven a step answers, the ten weighing
  formulas without a model (the pass's own work) and ten circuit formulas
  where the arithmetic steps look and decline (-4 to +364 ticks, the search
  equal). **The owner's decisions of 2026-12-02**: the confirming run is
  queued with both milder settings of variable addition as arms (unit
  `confirm`, `log/confirm-2026-12-02/`, bead `ayv.1`: the 2025 and 2024
  tracks at fresh seeds 4 and 5, arms shipped, the two arithmetic steps on,
  and each addition setting on top; started 2026-12-02 13:38); line 2 is on
  the backlog; the weighing-puzzle pass is in no arm, and the general form
  of its counting argument (things that pair up, and an odd number of them)
  is tested without the puzzle-specific part (bead `d96.17`,
  `tools/pair_parity.py`); line 4 is fine. No default is changed before the
  confirming run is read with the owner.
  *The confirming run* (2026-12-02 to 12-04; README, "The confirming run";
  `log/confirm-2026-12-02/read/analyse.py`): 6,248 runs, no contradiction,
  no answer that failed its check. Solved runs of 1,562: shipped 1,313, with
  the two arithmetic steps 1,320, with two-literal addition on top 1,318,
  with one round on top 1,316. **The two steps gain the same four Karatsuba
  checks of 2024 at both seeds, in half a second each, and lose nothing**:
  every other formula has the same search (ten circuit formulas pay up to
  364 ticks of looking), six more multiplier checks of 2024 and one of 2025
  drop from minutes to under a second, and the three other formulas that
  change sides are solves in the last 30 s of the limit. **Neither milder
  setting of variable addition solves more**: against the steps arm
  two-literal only is +26 -28 runs (23 formulas better, 19 worse), one round
  +29 -33 (24 better, 26 worse); on 2025 over seeds 2 to 5 two-literal only
  is 1,381 against 1,374 of 1,600 (25 formulas better, 17 worse) and one
  round 1,374 against 1,374. What the milder settings do: the three
  `mp1-Nb7` formulas in 6 of 6 runs (shipped 4 of 6); for two-literal only
  the pyramid formulas +11 -3 runs over four seeds (six formulas better,
  three worse: inside luck) and three single formulas lost at nearly every
  seed (`gm16spctrc`, `sted2_0x0_n219-342`, `Circuit_multiplier29`); and
  twelve `oski` formulas of 2025
  whose proofs the checker does not finish in 3,600 s with the shipped
  setting are confirmed with either milder one, at both seeds. The Karatsuba
  step reads one generator's multipliers (`lec_mult`), as the divider and
  sorter passes read theirs; the half-adder step is general. The 2026
  holdout was not looked at. **The owner's decisions of 2026-12-04: "1. Yes
  turn on default" for the two steps, and "2. Two literals" for variable
  addition** (I had recommended the steps on and addition as shipped; the
  owner took the two-literal setting with the solved count level, for the
  `mp1-Nb7` formulas and the proofs the checker finishes). *The default
  flip* (bead `ayv.2`; README, "The default flip of 2026-12-04"):
  `structkara` 1, `structarithunfuse` 1, `factorsize` 2 in
  `src/options.rs`; the old values in every stock option list
  (`tools/parity.py`, the test helpers' `STOCK_PATH`, fifteen tools); the
  helper solvers of the passes and the split run with variable addition and
  the arithmetic pass off, so the values do not reach them. Checked
  under work limits (`tools/as_baseline.py`, every exact field): the build
  of the confirming run given the three options against the new build with
  no option, 100 of the 100 medium formulas identical; the old values
  against the old default, 100 of 100; the stock path 9 of 9, and at parity
  with the C kissat on the tool's corpus and on three real formulas where
  variable addition runs (without `--factorsize=5` in the list one of them
  does 97.1M propagations where the C does 122.6M). On all 400 formulas of
  2025, each under its own work budget, the two are identical too
  (`log/flip-2026-12-04/flipcheck.sh`; the old values at 10G of work and
  the stock path, each on the 100 medium formulas: 100 of 100). The
  2026 holdout has not been run with the new defaults. Rules: **a setting that fixes the formulas it was
  found on and is level everywhere else is not a gain; read the formulas
  that change sides, not the difference of two totals, and count a formula
  once with its seeds together** (the same formula at two seeds is not two
  coins: the pyramid's +11 -3 runs were nine formulas, and the review's
  recount moved its p from 0.06 to 0.18; fourteen formulas are in both
  suites; `analyse.py`, `flip`); **count the proofs the
  checker finishes as a number of its own** (a setting can leave the solved
  count alone and still change which answers get confirmed).
  *The general pairing test* (2026-12-02; README, "Pairs and an odd count";
  `tools/pair_parity.py`, `tools/pair-parity/`, tools only): a reading built
  from unit propagation alone (failed literals, "not both", groups "exactly
  one of these", then elimination over even and odd, then a VeriPB proof by
  adding up and halving) refutes all ten weighing formulas without a model
  in 0.2 to 2.0 s, as written and in renamed copies (30 of 30 proofs
  accepted); the search gets `oddball_29_4_ttf` at one seed in four, near
  the limit (the old default at seed 4 in 1,619 s; not at seeds 2, 3 and 5,
  and not with the new default at seeds 4 and 5). On the 781 formulas of
  both tracks it fires on 14: those ten, two chessboard formulas the
  counting pass already answers, and two crafted formulas the search answers
  in two minutes; on 149 it runs into its time or memory limit. So it is
  general in form and gains one formula.
  *The pairing pass* (2026-12-02/03; bead `d96.17.1`; README, "The pairing
  pass"; `--structpair`, `src/structpair.rs`, **on by default since
  2026-12-05**, built and measured as an option that was off). The
  owner's decision of 2026-12-02: "Build and do a run against 2024 and
  2025". The tool's reading, ported into the stage before the search, behind
  the XOR reading, with a work limit of its own (`--structpairticks`,
  100,000K) in place of the tool's time limit, memory asked through
  `src/room.rs`, and the refutation written into the stage's VeriPB file
  before the empty clause is handed over. Where it refutes nothing it
  derives nothing, and the search is the one without it with the work clock
  higher by the pass's own work. In the solver it refutes the ten weighing
  formulas without a model and two renamed copies of each, alone and with
  the shipped options (60 runs, every proof through the gate, every count
  equal to the tool's; `tools/pair_pass_check.py`), for 4.5 to 66.5 million
  ticks. On ten other formulas the search is the same with it on (four of
  them pay the full limit). Where plain failed literals refute a formula the
  pass steps aside (`root-conflict`): the search answers those in seconds
  and its proof is cheaper to check. Eight units of the pass's work count
  as a tick: a judgement, not yet fitted on a quiet machine. The
  same-search check on the 400 formulas (2026-12-04, the first start, unit
  `pairrun`): with the pass off the build is the build before on 400 of
  400; with it on, 383 formulas have the same search with the clock higher
  by the pass's work exactly, 10 are refuted, 6 were cut by the check's wall
  limit, and `17.normalised` dies while it is read in both runs. The gate
  called that last one a difference and refused the clock runs; it is not
  one. A tick of the pass cost about 99 ns there, a tick of the whole run
  54 ns, so eight units a tick looks too cheap by about two times, and a
  formula that pays the whole limit loses 7 s typically and up to 96 s.
  *The run on both tracks* (2026-12-04/05, the second start, on the
  defaults of 2026-12-04; README, "The run on both tracks";
  `log/pair-run-2026-12-04/read/analyse.py`): seed 4, 1,800 s, shipped
  against shipped with the pass. **2025: 343 solved against 341; 2024: 320
  against 320; no contradiction, no answer that failed its check.** The
  pass refutes the ten weighing formulas of 2025 in 1.0 to 5.7 s, every
  proof confirmed: `oddball_29_4_ttf` is the formula gained, and the other
  nine the search refutes too, in 3.7 to 1,494 s. The second formula of the
  +2 is a solve at 98% of the limit with the same search. On 2024 it
  refutes nothing. Every other formula both arms solve has the same
  conflict count (652 of 661), and with six formulas compared afterwards
  every formula of 2025 has a same-search verdict (389 the same, 10
  refuted, `17.normalised`). Cost: the pass runs into its limit on 119 of
  the 400 and 75 of the 381 formulas; its work is 0.18% and 0.10% of the
  arm's tick PAR-2 sum; a formula at the limit loses 5 to 8 s under load
  and 2.3 to 7.5 s on an idle machine, where a tick of the pass costs 0.8
  to 2.2 times a tick of the search (1.45 in the middle of nine formulas;
  under load two to three times). The constant stays 8. **The shipped arm
  of that run is also the default flip on the clock**: against the arm
  `fsize4` of the confirming run, all 661 formulas both solve have the same
  conflicts and the same work, on 2024 too. **The owner's answers of 2026-12-05:
  "1. On by default." for the pass and "2. Not yet." for a look at the 2026
  holdout with the default set.** *The flip* (README, "On by default since
  2026-12-05"): `structpair` 1 in `src/options.rs`; `--structpair=0` in
  every stock option list (the same files as the flip of 2026-12-04; with
  every other pass off the stage would run for this pass alone); the
  helper solvers named it 0 already. Under work limits, every exact field:
  the build of the run given `--structpair=1` against the new build with
  no option, 100 of the 100 medium formulas identical; `--structpair=0`
  against the default before, 100 of 100; the stock path 9 of 9. The
  400-formula comparison was not run (the owner asked why more runs were
  needed after the run on both tracks; for one option of our own the
  sample was taken as enough). The 2026 holdout has not been run with the
  defaults of 2026-12-04 or with the pass. Rules: **when a pass goes on by
  default, a test that compared "the option given" with "no option" turns
  into a comparison of on with on and passes without testing anything:
  give the 0 by name in the helper**; **a work budget counts the pass's
  work, so a formula solved just under its budget with the pass off is
  cut with it on, in the same search**; **a
  gate that compares two runs has to say what it does with a formula that
  dies before the thing compared, in both runs** (one such formula stopped
  this run's first start).
- **The 2023 main track and two measurements, each with no solver code (2026-12-05/06; beads
  `SAT-playground-ami`, `sep`, `d96.18`)** — the owner chose three items after
  the pairing pass went on by default (solver README, "The 2023 main track: a
  third year" and "Memory requests: where they are made, and the time before
  the search"). *A third year.* 388 of the 2023 track's 400 formulas (12 are
  in the 2026 holdout and never read; `tools/track_report.py --year 2023`),
  the default beside the stock path, 1,800 s, seed 0: **293 v 258 solved**,
  +43 −8, no contradiction; 38 of the 43 gains are formulas a step of ours
  settles (parity 10, counting 11, symmetry 7, the free walk 4 on social
  golfer, arithmetic 3, the split 2, a decision-diagram count 1), 15 of the
  293 no solver of the 2023 competition solved. **The default loses the four
  `or_randxor` formulas, and the cause is the setting of 2026-12-04**:
  variable addition on two-literal clauses only never sees their repeated
  pieces (clauses of four to six literals); with kissat's size
  (`--factorsize=5`), also with one round only (`--factoreffort=0`), the
  default refutes them in 2 to 17 s. Both were then run on the 388 formulas
  (`log/sc2023-2026-12-05/run2023b.sh`, `read/analyse_b.py`; read beside the
  first run's default arm: the same build, seed, limit and harness): **293
  for the default, 291 for kissat's size, 291 for one round**, +8 −10 and
  +6 −8 against the default, no contradiction. So the settings are level on
  2023 as on 2024 and 2025; the four `or_randxor` formulas are the only
  difference with a cause, and everything else that changes sides is single
  models and refutations near the limit. What each setting loses for a
  reason over the three years: two-literal, `or_randxor` and three single
  formulas of 2025 (`gm16spctrc`, `sted2_0x0_n219-342`,
  `Circuit_multiplier29`); kissat's size, the `mp1-Nb7` models in two of six
  runs and twelve `oski` proofs the checker does not finish; one round keeps
  `or_randxor`, `mp1-Nb7` and those proofs, and loses the three single
  formulas much as two-literal does (1 solved run of 6 against 0; kissat's
  size 5). In totals one round is two solved runs behind two-literal on
  2024 and 2025 (1,316 against 1,318) and two formulas on 2023. **No default
  is changed without the owner's word**, and **a setting found on the
  formulas it fixes has to be run on the whole year, and looked up in the
  runs we have, before it is put to the owner as better** (I wrote that one
  round "has what two-literal was chosen for and does not lose these four",
  and then "loses none known", before reading either; both were too
  strong). our count engine refutes the family's other 7 in a
  second) and social golfer (12). The table is
  `benchmarks/rl/track_2023.tsv`. 2023 is a third suite to look at, not a
  holdout (the split was tried on its two `oisc` formulas). *Memory requests.*
  A note had said the search makes 120 small allocations a conflict; it had
  divided one run's whole count by its conflicts. Counted at two conflict
  limits the search makes 1 to 2 on most formulas and at most 181, under 1%
  of its instructions, all from kissat's inprocessing as ported (one site is a
  slip of the port: `kitten`'s trail is dropped where the C keeps its memory;
  not fixed yet, the owner's call). 99% of the requests are made once, by the
  stage before the search. **What costs time is that stage's own work where
  it finds nothing**: on formulas both arms solve with the same search the
  default takes 1.7 to 2.6 s longer in the middle, about 6.5 s on average
  and up to 304 s (the free walk on a formula without a model; the pairing
  pass at its limit and the symmetry refinement take 24 to 33 s each on two
  large formulas; the readings of the walk and the split 40 to 54 s on the
  largest). Rules: **a count over a whole run divided by its conflicts is
  not a rate: run to two limits and take the difference, and name the sites
  from a profile before quoting either**; **read a new year for the formulas
  only the stock path solves, and screen our own switches on them at once**
  (that found the addition setting in minutes); counts of allocator calls
  and instructions do not depend on the machine's load, so they can be taken
  on the four cores a 32-job run leaves free, at most four processes at a
  time. Tools: `log/alloc-2026-12-05/` (`shim/count_malloc.so`, `rate.py`,
  `upfront.py`, `sites.py`, `sitediff.py`).
  *The recovered counts handed to a solver that reasons with sums* (bead
  `d96.18`; solver README, "The recovered counts, handed to a solver that
  reasons with sums"; `tools/sums_try.py`, tools only). The counts and
  at-most-one groups our readers find on the 27 unsolved scheduling formulas
  of 2024 and 2025, given to Exact (cutting planes, venv
  `~/.cache/sat13-pb/venv`) and to CP-SAT (one worker) in four forms, 1,800 s
  a run: **7 of 27 answered**, every model checked, no two runs disagreeing.
  Five of the six `SC25_Timetable` formulas: the four models in 12 of 12 runs
  of Exact over three seeds (ours: 16 of 132 runs), and one formula of
  unknown answer refuted in 10 to 15 s; two of the nine `pcmax` formulas by
  CP-SAT with the weighted sums of `tools/wsum_read.py`; nothing on break
  scheduling, `ITC2021`, `j3037`, `worker`, or the 2023 track's two open
  timetable formulas. The refutation is plain adding up: 30 counts "at least
  2 of these 58" against 58 groups "at most one of these 34"
  (`log/sums-2026-12-05/read/core.py`). **Our count engine reads those counts
  and never checks them that way: a recovered count is only ever a network's
  cap, never a row with its need** (`card::build`); a toy shows it
  (`log/sums-2026-12-05/toy/toy.py`: 12 pupils who each need two of 23 slots;
  the default: no answer in 120 s). Candidate, not built, the owner's call:
  counts as rows in the engine's networks. Cutting-planes learning in the
  search (bead `dqk`) is not what this calls for. Rules: **recovered counts
  put beside the clauses they come from test nothing: a sums solver then
  explains every step by a pair and learns clauses (ten pigeons: no answer in
  60 s beside, at once in place); hand them over in place of what they say**;
  **a "no model" from an outside solver is its word, not a proof** (Exact's
  proof format is 1.1, our checker reads 2.0 and 3.0); when an outside solver
  refutes a formula fast, ask it for the smallest contradictory set
  (`extractMUS`) before proposing a method: it named the argument in 36 s.
  **The owner's answers of 2026-12-06: "A. One round", "B. Yes", "C. Do all
  three".** *A, the default of variable addition* (bead `ayv.3`; README, "One
  round of variable addition, on by default since 2026-12-06"): `factorsize`
  5 again and `factoreffort` 0 (kissat: 50) in `src/options.rs`;
  `--factoreffort=50` in every stock option list beside `--factorsize=5`.
  Under work limits, every exact field: the build before given the two
  options against the new build with no option, 100 of the 100 medium
  formulas identical; the new build given the old values against the build
  before, 100 of 100; the stock path 9 of 9, and at parity with the C kissat
  on the tool's corpus and on three real formulas. It is level in solved
  formulas with the setting it replaces, not a gain. The 2026 holdout has not
  been run with it. *B, the slip of the port* (bead `sep`): `kitten` keeps
  its trail's memory; the same search on 100 of 100 and 9 of 9; the search's
  allocator calls drop by a third to two thirds on the five formulas where
  it asked most. *C1, counts as rows* (bead `d96.19`; README, "Counts as
  rows"; `--carddemand`, built and measured as an option that was off,
  **on by default since 2026-12-06**, below): in the count engine a
  recovered count was only ever a network's cap. With the option, the counts
  that want two or more are rows against the at-most-one groups over their
  literals (the grid reader's columns and cliques of the file's own pairs;
  a literal counts for the group that holds the most of the counts'
  literals), read once at the root before the first look, a contradiction
  taken and nothing else (`card::build_demand`, `card::demand`,
  `room::Step::Demand`). It refutes the pupils toy (12 pupils who need two of
  23 slots: 2.6 s, the default no answer in 120 s) and
  `SC25_Timetable_C_495_E_43_Cl_35_D_7_T_58` of 2025 in 13 s, the proof
  through the gate; the answer was not known and 33 of our runs never got
  it. On the 1,169 formulas of the three tracks a network forms on 84 and
  the read refutes two (that one, and a 2023 formula the default refutes in
  1.7 s), none with a model. Where it refutes nothing the search is the same
  (294 of 296 formulas to 100,000 conflicts, the work higher by the option's
  own, exactly; 2 cut by the wall limit), and with the option off the build
  is the build before (100 of 100, 9 of 9). The review found two rules of
  the engine broken for the new networks (CONVENTIONS, "The card engine"):
  **a new kind of network has to be named where the stage decides to keep
  its proof file open, and its build has to put its work on the clock at
  every poll**. *A bug found by its test* (bead `ayw`): the grid reader's list of
  what a literal excludes grew by plain doubling, and under limits of 28 to
  36 MB a run died in the stage before the search, with every option as
  shipped; it asks first now (`room::make_room`). *C2, interval matching*
  (bead `d96.20`; README, "Interval matching: why 7 fall and 13 do not"; a
  study by a delegated agent, its key numbers run again): the 20 formulas
  are a matching that is short by one; the reader hands the engine the rows
  in partial grids and on 13 no grid holds the whole shortage; one network
  of every row, read once, would be short on all 20 and on `worker_30_60_25`
  and `worker_40_80_40` of 2024 (every refutation accepted by VeriPB), and
  on none of 40 formulas with a model. Proposed, not built: that
  whole-formula check. *C3, the time before the first conflict* (bead `594`;
  README, "The time before the first conflict, step by step";
  `benchmarks/rl/passtime_2026-12-06.tsv`): our steps are 48% of the 31,600
  s the 1,169 formulas take to their first conflict; the free walk 7,600 s
  on 26 formulas (15 of them without a find, up to 979 s), the symmetry
  passes' refinement 2,672 s, the pairing pass 2,575 s; a unit of the last
  two costs 36 to 41 ns in the middle and 178 to 362 at the 90th
  percentile, where a search tick costs about 54. Rules: **a prototype of a
  matching check has to give every literal to one group, and which group
  decides whether a shortage is seen** (pairs alone, columns alone, both by
  size: three different answers); **a profile file named by the formula
  alone is shared by a formula that is in two suites**; **a new test under
  memory limits can find an old hole: run it with the option off before
  blaming the change**.
  **The owner's answers of 2026-12-06 to the three decisions that came of
  C: "1. Yes" (counts as rows on by default), "2. Yes" (build the
  whole-formula matching check as an option and measure it on the three
  years), "3. Measure this after the above changes and then recommend" (the
  time before the search).** *1, the flip* (bead `d96.21`; README, "Counts as
  rows", "On by default since 2026-12-06"): `carddemand` 1 in
  `src/options.rs`; `--carddemand=0` in every stock option list (the option
  acts only with `card` on, but tests and tools turn `card` back on alone on
  top of the list). Under work limits, every exact field: the build before
  given `--carddemand=1` against the new build with no option, 100 of the
  100 medium formulas identical; the new build given `--carddemand=0`
  against the build before, 100 of 100; the stock path 9 of 9; the two
  formulas the read refutes are refuted with no option, both proofs through
  the gate. A check of the wiring, not a new measurement. The 2026 holdout
  has not been run with it. *2, the matching pass* (bead `d96.24`; README,
  "The matching pass"; `--structmatch`, `src/structmatch.rs`, built and
  measured as an option that was off, **on by default since 2026-12-07**,
  below): a pass of the stage behind the pairing pass. On the file as
  written, every clause whose literals all have a "not both" partner is a
  row (rows share no literal, the shortest first), the rows' literals are
  covered by groups of literals that all exclude each other, and one largest
  matching of rows to groups is tested; when a row is left out, the rows an
  alternating search reaches and their columns are checked from the file
  alone and written as a VeriPB proof, and the empty clause is handed over.
  Alone in the stage it refutes 58 of the 1,169 formulas of the three
  tracks, none of the 454 known to have a model: **15 that the default
  leaves unsolved, the 13 interval-matching formulas of 2023 and the two
  `worker` formulas of 2024** (0.5 to 0.9 s a run with the shipped options,
  22 of 22 proofs through the gate), and 43 the default solves another way.
  It costs 33.9 s in all on the 1,038 formulas where the stage runs (2.0 s
  at the most). With the option off the build is the build before (100 of
  100, 9 of 9); with it on, 362 of 392 formulas have the same search to
  100,000 conflicts with the work higher by the pass's own exactly, 26 are
  refuted, 4 were cut by the wall limit. It is a pass of its own and not a network of the count engine, as
  the proposal had said: the engine's read comes after kissat's first
  simplification. **The counting pass of October (`structcount`) makes the
  same kind of argument**; it uses its whole limit on these 22 formulas and
  refutes none, and it refutes two chessboard formulas this pass does not,
  so both stay. Rules: **before building a check, look for a pass that
  already makes the argument, and run both alone on the tracks** (that
  comparison found a fault of the first version: with "one chair a guest"
  pair clauses it made columns out of one guest's chairs, and missed 11
  formulas; a column now grows by another row's literal first); **a
  refutation should rest on a check that does not use the search that found
  it** (here: rows that share no literal, every two literals of a column a
  pair clause read again, fewer columns than rows), so that a change to the
  heuristics cannot make it wrong; **a test that leaves a cut pass's
  formula to the search needs a formula the search can do** (21 pigeons in
  20 holes hung the first test run). *3, the time before the search, again*
  (bead `d96.25`; README, "The time before the search, measured again";
  `benchmarks/rl/passtime_2026-12-06b.tsv`; no solver code): the sweep of
  bead `594` with the new default and with the matching pass on. The two
  changes cost almost nothing there (the count engine's build 13.2 to 15.1 s
  summed over the 1,169 formulas, the matching pass 19.4 s; two sweeps
  differ by 2% with nothing changed). **None of the three remedies of
  `d96.23` would gain a formula we know of, and the recommendation put to
  the owner is to do none now.** The pairing pass's ten finds all come
  within 2 s on formulas of 106,000 to 648,000 clauses; a limit that shrinks
  with the formula above a million clauses would save about 860 s of its
  2,523 s and lose none, 570 s of it on formulas we solve, and no formula of
  2023 or 2024 solved in the last 100 s spends over 2 s there. The symmetry
  and point passes find something on 18 of the 72 formulas where their
  refinement takes 10 s or more. The walk on its 26 formulas (seed 0, 1,800
  s): 12 solved as shipped, 11 with a third of its budget, 5 without it.
  Rule: **a step's long runs are worth cutting only where the formulas
  behind them get solved; look up what became of those formulas before
  proposing a limit** (here most of the walk's fruitless time is on formulas
  that stay unsolved whatever is done).
  **The owner's answers of 2026-12-07: "1. Yes on by default" for the
  matching pass, and "2. Yes on by default" to "leave all three timing items
  as they are?"** (read as: the pairing pass, the symmetry and point passes
  and the walk stay on by default with their limits; no limit is changed).
  *The flip* (bead `d96.27`; README, "The matching pass", "On by default
  since 2026-12-07"): `structmatch` 1 in `src/options.rs`;
  `--structmatch=0` in every stock option list (with every other pass off
  the stage would run for this pass alone) and in the one test list that
  means "everything off" without `STOCK_PATH`; the pass's tests give the 0
  by name in their helper. Under work limits, every exact field: the build
  before given `--structmatch=1` against the new build with no option, 100
  of the 100 medium formulas identical; the new build given
  `--structmatch=0` against the build before, 100 of 100; the stock path 9
  of 9; the 26 formulas the pass refutes with every other pass on (20
  interval-matching, 2 worker, 4 round-robin of 2025) are refuted with no
  option, 26 of 26 proofs through the gate. A check of the wiring, not a new
  measurement: no track was run on the clock with the new default, and the
  2026 holdout has not been run with it.
- **Three items with no solver code after the matching pass went on
  (2026-12-07/08; beads `SAT-playground-mnj`, `5xl`, `hz3`)** — the owner's
  "Let's do 2-4" of 2026-12-07 (solver README, "The three tracks on the clock
  with the defaults of 2026-12-07", "The formulas other solvers solve in
  minutes and we do not", "Timetable models: what the solver that reasons
  with sums has and we lack"). *Fresh totals.* Today's default (the frozen
  build `b3aa5dba`), seed 0, 1,800 s: **343 of 400 on 2025, 321 of 381 on
  2024, 305 of 388 on 2023**, 969 of 1,169 (the last seed-0 runs with the
  defaults of their days: 344, 313, 293); no contradiction, no failed check;
  512 of the 564 refutations have a confirmed proof and 52 are not finished
  by the checker (the eight `oisc` formulas of the split among them). 27
  gains and 3 losses have a cause, each predicted when its change went in
  (the matching pass 15, one round of variable addition 6 gained and 3 lost,
  the Karatsuba step 4, the pairing pass 1, counts as rows 1); 18 gains and
  23 losses have none (30 of those 41 are models). Two more refutations of
  2024 (`FmlaImplyChain_3_7_7`, `REGRandom-K4-L2-Seed35`) come back with
  `--factoreffort=50` at one seed, so the one-round setting probably costs
  them too. The table is `benchmarks/rl/totals_2026-12-07.tsv`. Rule: **one
  seed moves a year's total by a handful with no cause (41 formulas changed
  sides here): read the formulas that have a cause, not the difference of two
  single runs**. *The screen.* 26 formulas of 2023 and 2024 that we left
  unsolved and the competition's solvers solve (19 by seven or more of them
  with the fastest under 600 s). At three seeds, as shipped and on the stock
  path: 7 are solved by today's default, 3 sit at the time limit (hash
  tables of 50 to 100 million clauses, solved at 1,655 to 1,800 s), 1 looked
  like "only the stock path solves it" and was luck, 9 were screened with 26
  of kissat's switches one at a time, 6 were left. **Nothing is wrong with
  our own steps.** One switch holds at three seeds: **the stable mode all
  the time (`--stable=2`) finds a model for six of the ten large
  production-planning (`PRP`) formulas of 2023** (14 of 24 runs on eight of
  them where the default has 0 of 24; four of them at every seed). On the
  133 formulas unsolved today that have a model or an unknown answer, at a
  fresh seed: 26 solved with it against 16 as shipped, 17 only with it and 7
  only without; without `PRP` 12 against 7, inside what one seed gives. What
  it costs on refutations was not measured: not proposed as a default.
  **The owner's answer of 2026-12-08: "Stable mode - don't change current
  defaults."** It stays a finding. `--warmup=0` was the screen's seed (3 of 9, all at seed
  0). The structural variant of variable addition (`--factorstructural=1`)
  and more local search found nothing on the formulas that solvers with
  those methods win. Rules: **a formula that only the stock path solves at
  three seeds is not yet a cause: look at what the suspected step derives
  there, and run eight more seeds** (the 1,024 "derived units" under the
  symmetry step's name on `ContextModel_output_6_3_8` were the file's own
  units, and the default finds the model at 7 of 11 seeds); **switching a
  step of ours off where it finds nothing gives the same search, so such
  runs are not fresh samples**; **a lead from a one-seed switch screen is
  run at fresh seeds before it is believed** (one of two was the seed).
  Tables: `benchmarks/rl/others_screen_2026-12-07.tsv`,
  `stable_reach_2026-12-08.tsv`. *Timetable models.* Why Exact finds the
  four `SC25_Timetable` models every time: the files' own encodings lose
  nothing in propagation (29,293 sampled cases on six formulas); plain
  clause learners find no model (0 of 48 runs; the C kissat 4 of 12, ours 7
  of 32); MiniSat and Glucose with the counts held as counts find none (0 of
  24); Exact with its learning cut down to counts finds 8 of 8, and the
  build of Exact here has no LP solver in it. **What finds them is learning
  counts during the search.** It also finds, at every seed tried, the two
  timetable models of 2023 that today's default missed at seed 0 (4 of 4
  runs, 25 to 76 s). On 22 other formulas with an unfound model where our
  reader recovers counts or groups, Exact finds none. So
  cutting-planes learning (bead `dqk`) would gain these timetable formulas
  (four of 2025 and reliability on two of 2023) and nothing else that was
  tried: **not proposed**. Its notes cannot be read out of Exact's Python
  interface (it prints its input only), so "give our solver those notes" is
  untested. Rule: **to tell what an
  outside solver's edge is, take its parts away one at a time (native
  constraints with clause learning: MiniCard, GlueCard; its own learning cut
  down), and test the cheapest explanation first: does propagation over the
  file already give what the native constraint would?**
- **Count notes: three measurements, no build (2026-12-08/09; bead
  `SAT-playground-d96.29`; solver README, "Count notes: does handing them
  over help, where do they arise, and a start from a rough solution")** —
  the owner on the timetable finding: "This one seems reasonable, using
  higher level info to add a stronger clause. Don't want to add something
  specifically for this family, but could we generalize it with this idea?",
  then "Try both measurement. When actually implementing, I'd expect that
  it's a no-op/zero cost on other families where this issue isn't detected.
  I'd also like to make sure it's in the context of a more general framework
  of learning higher level info." **Those two conditions stand for any build
  in this line.** Measured, no solver code (`log/notes-2026-12-08/`): (1)
  *The notes handed over.* Every constraint Exact derives is read back from
  its proof log (`pol_replay.py`; with `bits-learned=1` it finds the model
  in 30 of 30 runs on six timetable formulas) and given to clause learners:
  MiniCard and GlueCard with all its count notes held as counts, 0 of 24
  runs (with its clause notes 0 of 24, with none 0 of 56); our solver with
  the count notes as clauses 3 of 24, with the clause notes 4 of 24, as
  shipped at the same seeds 11 of 24. **A count learner's notes do not help
  a clause learner; adding clauses or counts worked out beforehand is
  measured out.** What is left is the large form, counts added up inside
  the search at every dead end, and nothing here shows it would work in our
  solver. (2) *Where count notes come up* (Exact as the meter, 300 s, 105
  formulas): on none of the 23 formulas where our readers recover no count
  and no group; on 59 of the other 82 at no dead end or under 1%; at 1% or
  more on 23: all ten timetable formulas (13 to 16%), round robin, and a
  handful we already solve. So a build could be a no-op where nothing is
  recovered, and its reach as measured stays the timetable family. (3) *A
  start from a solution of the simplified problem* (the file rewritten so
  that the first values are that solution): 12 of 24 against 11 of 24 at
  the first four seeds, with 9 of 16 against 4 of 16 on the formulas of
  2025; at eight fresh seeds 24 of 48 against 26 of 48, with two controls at
  15 and 17. No gain. **Not proposed for building; the owner's call.** A
  design note for the general framework is in the README section: engines
  that hold constraints in the vocabulary of recovered structure, with
  three duties (hold them, explain what they force, offer a note of their
  own kind at a dead end they took part in); the parity engine is the first
  of that kind and a count engine would be the second. Rules: **a lead from
  four seeds is run at eight fresh seeds with the shipped solver beside it
  before it is told as a result**; **print what each arm of a test was
  given before reading its result** (one arm's cut left it with no notes,
  and its "0 of 24" looked like the others); the shipped solver's own rate
  on four formulas with a model was 7 of 32 at one set of eight seeds and
  16 of 32 at another. Tables:
  `benchmarks/rl/count_notes_meter_2026-12-08.tsv`,
  `count_notes_runs_2026-12-08.tsv`.
- **Theory engines: cutting planes over recovered cardinality constraints, a
  survey of the unsolved families, and input enumeration (epic
  `SAT-playground-d96.31`, 2026-12-09)** — the owner: "Build the cutting
  plane conflict analysis and test it out. Also look over all other instance
  family we've seen and see if there are other theories we can build a
  similar engine for like the parity one. Build those out and test on those
  instances." (solver README, "Theory engines: cutting planes over recovered
  cardinality constraints, a survey of the unsolved families, and input
  enumeration"). Three options were built and measured as options that
  were off. **Since 2026-12-11 the cutting-planes pass (`structplanes`) and
  the input enumeration (`structenum`) are on by default, the owner's
  "1. On", "2. On" after the run on the clock (below); the engine in the
  main search (`cuts`) stays an experiment and is off.** *The engine* (`--cuts`, `src/cuts.rs`). A cardinality
  constraint is "at least k of these n literals". The engine holds the
  recovered ones in the search, each watching k + 1 literals; records a
  constraint as an alternative reason for a literal that a clause assigned
  first (the CNF still holds the constraint's encoding, so clause
  propagation always gets there first, and without this the second analysis
  is plain resolution); and at a conflict a constraint took part in runs a
  second conflict analysis by generalized resolution (cutting planes: add a
  multiple of the reason so that the literal cancels, then saturate), whose
  result, reduced to a cardinality constraint with k >= 2, is kept and
  propagated. kissat's own analysis, learned clause and backjump are
  untouched. 11 pigeons in 10 holes on the stock path: 10 conflicts against
  147,461. **It does not find the timetable models; it loses them**: six
  formulas, eight seeds, 1,800 s, models found in 26 of 48 runs by the
  default, 13 with 5,000 learned constraints kept, 8 with 100,000. So
  Exact's models do not come from cardinality constraints learned beside a
  clause-learning search, and what does give them is not identified. It
  refutes `php18-mixed-15percent-blocked` (2023) and `sgen1-unsat-121-100`
  (2024), which the default and every solver of those competitions leave
  unsolved; on the 45 unsolved formulas where Exact learns cardinality
  constraints a run of 1,800 s adds one more refutation at one seed
  (`dubois50.cnf.mis-99.debugged`). In the main search it writes no proof (a
  learned constraint rests on learned clauses, which the VeriPB file does
  not hold) and does not attach when a proof file is given. *The pass*
  (`--structplanes`, `src/structplanes.rs`): the engine in a helper solver
  before the search, at most 20,000 conflicts and 30M ticks for the whole
  pass, its run written into the VeriPB proof (each learned clause a `rup`
  line, each learned constraint a `pol` line with its clauses restated). On
  the 1,169 formulas of the three tracks: 11 refuted, every proof through
  the gate, and 26 models, every one checked; no contradiction. Two are new
  (the two above), three go from 5 to 20 minutes to under half a second
  (`fixedbandwidth-eq-31`, `-37`, `iso-icl004`), the rest are formulas the
  default answers in under 90 s. Where a constraint is recovered and nothing
  is found (583 formulas) it costs 23M ticks, about a second; where nothing
  is recovered (247), nothing. Its refutation of `php18-mixed` depends on
  the order of the clauses (61 of 80 renamed and shuffled copies). *The survey* (a delegated agent;
  `log/theories-2026-12-09/report.md`) of the 200 lines the default leaves
  unsolved: **no second theory supports an engine of the XOR engine's
  kind**. By measured evidence: trying every input value of a circuit with
  few inputs 21 lines, cutting planes 6, an XOR reader that accepts a clause
  subsumed by a shorter one 1 (`two-trees-511v`), lex-leader symmetry
  breaking 1 (`bphp_p23_h22`), weighted sums 2 of 9 `pcmax` (known); nothing
  for polynomial equations over GF(2) beyond XOR, order and difference
  constraints, graph constraints, all-different beyond cutting planes, or
  word-level arithmetic. Two later experiments measured linearization
  and symmetry during the search on the formulas left unsolved. See
  the solver README, "Linearization and the search with derived clauses"
  and "Using symmetry during the search", for the results and limits. *Input
  enumeration* (`--structenum`, `src/structenum.rs`): gates are read by
  meaning (in a group of clauses over at most six variables a variable is
  determined when no value of the others allows both of its values), a set
  of input variables is chosen from which unit propagation over the gates
  computes all the others, and with at most 34 inputs every input value is
  evaluated, 512 at a step; a surviving value is checked against every
  clause before it is answered, and when none survives the step says
  nothing. The reading is in the structure pass (20M ticks at the most);
  the enumeration is a turn of the search loop, once the search has done as
  much work as the enumeration is estimated to cost. It does not read gates over more than six variables (the
  random-gate circuits of 2024). *The same-search checks, on the committed
  build*: with the three options off, 100 of the 100 medium formulas and 9
  of 9 on the stock path are identical to the build before in every exact
  field; with the pass and the enumeration on, 386 of the 400 formulas of
  2025 have the same search to 100,000 conflicts with the work higher by
  the two steps' own work exactly, 8 are answered by a step, 6 were cut by
  the wall limit, none differs. *The three tracks on the clock with both
  steps on* (2026-12-10/11; bead `d96.31.14`; the owner: "Ok bigger runs in
  the stuff that look promising : structplanes, structenum"; README, section
  7 of "Theory engines"; `log/clock-2026-12-10/analyse.py`,
  `benchmarks/rl/clock_2026-12-10.tsv`): the default beside the default with
  `--structplanes=1 --structenum=1`, started side by side, seed 0, 1,800 s.
  **986 solved runs of 1,169 against 965** (2023: 321 v 303; 2024: 321 v
  319; 2025: 344 v 343), wall PAR-2 0.923, no contradiction, no answer that
  failed its check (934 and 913 confirmed, 52 not finished by the checker
  in each arm). The 22 gained runs are all answers of a step, as predicted
  before the run was read: the pass refutes `php18-mixed-15percent-blocked`
  and `sgen1-unsat-121-100`; the enumeration found checked models on the circuits where it succeeded. All 59 answers a step gave were confirmed.
  On the 927 runs both arms solve where no step answers, the conflict count
  is equal and the work is higher by exactly the steps' own work. Cost: the
  pass runs and finds nothing in 583 runs (13.4G ticks, about 0.06% of the
  arm's tick PAR-2 sum, half a second in the middle); the enumeration took
  its turn without a model in two runs (0.5 s; 157.6 s on `mulhs016`,
  unsolved either way). One run is lost,
  and it is not a cost of a step: on the idle machine the default, both
  steps and each step alone refute it with the same 86,538 conflicts in
  1,380 to 1,385 s; in a 32-job run that same search takes 1,500 to over
  1,800 s with the core and neighbours a run gets. One seed; each
  step alone was not an arm. **The owner's answers of 2026-12-11: "1. On"
  for the pass and "2. On" for the enumeration.** *The flip* (bead
  `d96.31.15`; README, "Theory engines", "On by default since 2026-12-11"):
  `structplanes` 1 and `structenum` 1 in `src/options.rs`;
  `--structplanes=0 --structenum=0` in every stock option list; the helper
  solvers of the passes and of the split name both 0, and the incremental
  test mode turns both off. Under work limits, every exact field: the build
  of the clock run given the two options against the new build with no
  option, 100 of the 100 medium formulas identical; the new build given
  the two zeros against the build before, 100 of 100; the stock path 9 of
  9; and the new build with no option reproduces all 59 rows of the clock
  run that a step answered (the same answer, conflict count and work; 42
  models checked, 11 proofs through the gate). A check of the wiring, not a
  new measurement: no track was run on the clock again, and the 2026
  holdout has not been run with it. **With the pass on, a small formula
  that the count engine or the search used to refute is refuted by the
  pass's helper solver first, and the reader of cardinality constraints
  runs with `--card=0` too**: four tests of the count engine and its reader
  under the binary's defaults had silently become tests of the pass and
  were given `--structplanes=0` by name. Rule: **when a pass that answers
  before the search goes on by default, run the whole test suite with
  `--no-fail-fast` and read every test that runs the binary's defaults:
  a test of a later step on a small formula now tests the new pass.** *An incident in that run*: in the first 40
  minutes of the 2023 track 54 runs died on a failed write of their proof
  (the disk was full for moments; all among the first 104 formulas). What
  filled it was not found (1.3 TB free before and after, the same runs did
  not do it again). The first 130 formulas were run again and their rows
  replaced; a watch logged the disk for the rest of the run. Rules: **watch
  the disk in a long run; a run that ends without an answer before its
  limit is read for its cause before any total is quoted** (the first
  reading of 2023 had 54 rows that were not results); **write down what a
  run is expected to show before reading it**. *An old memory hole, fixed on
  the way* (bead
  `SAT-playground-inx`, in the default path): kitten, the small solver of
  kissat's sweeping, appended to its watch lists with no question about
  memory, and a run under an address-space limit died in the sweeping step
  in a window of limits 96 KB wide. The memory tests try limits a megabyte
  apart and had passed because the window lay between two of them; this
  work's binary is 155 KB larger and moved the window onto one. Rules: **a helper solver that
  is loaded from the structure pass's formula has to skip the tautology
  slots** (loaded as empty clauses they "refuted" `gm24sparrc`; VeriPB
  rejected the proof, and without a proof file the answer would have
  stood); **any new consumer of that formula is run through the proof gate
  on real formulas before an answer of it is believed** (the fuzzed
  formulas had no tautology); **a fuzzer of small random formulas cannot see a
  fault that needs a long run** (both fuzzers were clean on a build whose
  proofs VeriPB rejects after the helper renumbers its variables: keep a
  tool that perturbs the real target formulas, `tools/cuts_variants.py`,
  and run every
  proof of it through the gate); **a constraint's literal is named in a
  proof by the constraint's own stored external literal, never through the
  solver's table, which names one variable for all root-fixed ones after a
  renumbering**; **read a census for the step's own work against its limit,
  not only for its answers** (40 formulas were at up to four times the
  pass's limit and no test saw it: the search looks at a work limit between
  conflicts, and one analysis of an engine has to be given what is left of
  it); **a memory sweep a megabyte apart can miss a window of 96 KB, and
  the window moves with the size of the binary: when a memory test fails
  after a change, run the formula 16 KB apart on the build before**
  (`prlimit --as`, the test's own options) **before reading it into the
  change**; **a pass's proof is work of the pass, in
  ticks: count every piece before a line is written** (the replayed lines,
  the restated clauses, the readers' own proofs); **an engine's tables ask
  `room` before they grow, and a set of "seen" items grows only with the
  kept ones**; **a memory test that counts "the run did not die" has to
  check that the run it compares with answered**; **read a unit's log and
  count its processes seconds after starting it** (a run that died on a
  Python error wrote its "DONE" line, and two hours went by); a lookup of a
  formula by `year/name` misses 50 of the 1,169 (a formula of several
  tracks is stored once). The Codex review took ten rounds, with findings
  in rounds 1 to 7 and 9 (one of them the rejected proof, the others limits
  of memory and work and an assertion of a debug build) and none in rounds
  8 and 10; **run the new test files once without `--release`, so that the
  solver's assertions are compiled in**. The reviewer service stopped twice
  with "This content was flagged for possible cybersecurity risk", and each
  time one unchanged re-run went through. Tools and
  tables: `tools/cuts_fuzz.py`, `tools/cuts_fuzz_gate.py`,
  `tools/cuts_variants.py`, and in `log/cuts-2026-12-09/` (not in the
  repository) `census.py`, `samecheck.py`, `tables.py`, `final3.sh`;
  `benchmarks/rl/cuts_runs_2026-12-09.tsv`,
  `structplanes_census_2026-12-09.tsv`, `structenum_census_2026-12-09.tsv`.
  The 2026 holdout was not looked at.
  *Gates over more than six variables in the enumeration* (2026-12-12; bead
  `d96.31.8`, the owner's "1. Yes" of 2026-12-11 to the reader extensions;
  solver README, "Gates over more than six variables in the input
  enumeration"; option `structenumwide`, **on by default since 2026-12-14**). The
  enumeration's reading also takes a gate with several outputs that is
  written as a relation: over its k variables, 7 to 16, one clause of k
  literals for every value combination that is no row of its table (6
  inputs and 6 outputs: 4,032 clauses of 12 literals). A look before the
  reading finds such groups by a hash of the variable set; in the cut a
  constant removes the rows that disagree with it, a variable on which the
  rows that are left agree is a constant, and a group gives its other
  variables once its rows differ pairwise on the known ones. On the 1,169
  formulas the look reads groups on 21 lines (the 17 random-gate circuits of
  2024 and 2025, and four formulas with parity constraints of seven
  variables written out) and costs 29.7M ticks in all on the 822 where it
  keeps none. On the clock beside the default (seed 0, 1,800 s): **21 solved
  against 20**; the gain is
  `circuit_32in64out_with_150gates_6in6out_dist256_seed1` (2024, solved by
  no main-track solver; a model after 137 to 180 s at three seeds, the
  default none at three), and seven more circuits take a ninth to two
  thirds of the time. The same search on 370 of the 400 formulas of 2025
  (the run had both reader options on: 23 where one of them read something
  and 7 cut by the wall limit were not compared). Four circuits are declined
  for more than 34 inputs, and on five the step's delay keeps the
  enumeration from its turn. Rules: **measure a reading with a tool on the
  three tracks before building it** (`tools/wide-gates`: the census named
  seven files of another kind that the reading takes, and showed that a
  slot table larger than the cache doubled the look's cost); **in a cut, a
  group computes a variable only when the variable is known nowhere, by the
  cut's own table** (CONVENTIONS, "Gates over more than six variables");
  **a comparison run with two new options on cannot tell their shares apart
  where one of them reads something: give each option an arm of its own**.
  The 2026 holdout was not looked at.
  *Parity constraints with a clause subsumed by a shorter one* (2026-12-12/13;
  bead `d96.31.9`; solver README, the section of that name; option
  `gausssubsumed`, **on by default since 2026-12-14**). The parity engine's reading also
  takes an XOR constraint one of whose clauses is missing when a shorter
  clause of the formula lies inside the missing one (`x xor y xor z = 0`
  with `(x y)` in place of `(x y -z)`); the parity pass before the search
  does not. It reads a constraint on 82 of the 1,169 formulas; on those, at
  seed 0 and 1,800 s, **64 solved against 60**, no loss, no contradiction.
  The gain with a cause is `two-trees-511v` (2024): 509 constraints in
  place of 433, elimination fixes 120 variables at the build of the matrix,
  a model with no conflict in half a second at three seeds (the default: one
  seed in three). `StConn_8_32` is refuted in 18 s in place of 514. The
  other moves (three ContextModel and `002` models gained, one ContextModel
  9 times slower) are a changed search: the engine is attached, derives
  nothing, and keeps its variables out of variable elimination until it
  turns itself off; on 20 formulas the option builds it for nothing (739M
  ticks). The reading costs 458M ticks over the three tracks. The readers
  agent stopped on its model's usage limit before the commit; the
  orchestrator ran the gates again and the 8 formulas the final build reads
  that the clock run lacked. Rule: **when a review changes what a reading
  takes, run its census again before the clock run is read**. The 2026
  holdout was not looked at. Both extensions are enabled by the owner’s
  decision on 2026-12-14. The combined comparison (`d96.31.16`, finished
  December 16) gave 995 answers on 1,169 entries at seed 0. The old
  settings gave 990 and 989 on two runs. Five extra models passed their
  checks, with no lost answers. Wall PAR-2 fell 1.96% and work PAR-2
  fell 2.46% against the first control. Of 995 answers, 942 were
  checked. The other 52 proofs and the model on `17.normalised` reached
  checker limits. On 2025 alone all three runs answered the same 345
  formulas. See the solver README, “Enabling wide gates and subsumed
  XOR clauses together”, and `benchmarks/rl/readers_2026-12-14.tsv`.
  *Lexicographic ordering of interchangeable rows* (2026-12-14, `d96.31.10`).
  The optional static symmetry pass compares neighboring rows so the first
  differing bit of the earlier row must be zero. It added clauses on 63
  of 1,169 entries. In three matched pairs per input it refuted
  `bphp_p23_h22` in 0.4 s at all three seeds where the old default timed
  out. On `noL-11-0` it found no model where the old default found two.
  All five answers passed their checks. Leave `--structsymlex` off.
  In the full comparison on December 16–17 (`d96.31.17`), ordering
  returned 991 answers with 939 checks passed on 1,169 entries. Two runs
  of the current default gave 993 and 994 answers, with 940 checks passed
  each. On the 63 entries with added clauses, all three settings answered
  54 and verified 53. Ordering again gained `bphp_p23_h22` and lost
  `noL-11-0`. Against the first default, wall PAR-2 rose 0.07% and work
  PAR-2 fell 0.50%. Keep ordering off. See the solver README under the
  same heading and `benchmarks/rl/symlex_years_2026-12-16.tsv`.
  *Choosing a search mode from the input* (2026-12-14, `d96.32.1`, solver
  README "Predicting a schedule from the input"). Focused mode favors
  variables in recent conflicts. Stable mode uses longer-term activity
  scores. The default still alternates. The optional classifier uses the
  header and a prefix of the original clauses. `--modeselect=1` applies
  the prediction, `--modeselect=2` only reports it and charges its work.
  The 916 development and 230 validation formulas are distinct across
  years. In the seed 0 replay on validation it switched 24 schedules and
  gained two answers while losing one. Wall PAR-2 fell 2.6% and work PAR-2
  rose 1.2%. At fresh seed 2 (December 15), both the default and the
  rule answered 197 of 230 validation formulas. Stable search gained a
  PRP model and lost an oddball model. Wall PAR-2 rose 0.3% and work
  PAR-2 rose 3.8%. The two extra completed checks (184 against 182)
  were on unchanged searches. The 88 switched development formulas
  gave 82 answers against 74 and helped fit the rule. Keep the selector
  off. See `benchmarks/rl/mode_fresh_2026-12-14.tsv`. Use
  `tools/mode_selector.py` to reproduce the rule. The 2026 holdout stays
  excluded. Dynamic symmetry and polynomial linearization are parked.
- **Parts of a formula: modules, abstraction and cores (beads `SAT-playground-d96.34`
  to `d96.45`, 2026-12-16 to 19)** — the owner's line for the second of two
  hypotheses about the formulas still unsolved (2026-12-17): "some of them
  need higher order theories", which is what the theory engines are for, and
  "some of them probably just need better search or better techniques",
  which is this line. **Read every result here for what it says about the
  unsolved formulas, and say which hypothesis it bears on.** (1) *Modules of
  at most 16 variables* (`d96.34` to `d96.43`; solver README, "Solving small
  parts of a CNF separately"; `plan/cnf-modules.md` and seven more reports):
  hiding them and refining gave candidates that unit propagation over the
  original clauses refuted at once; adding their short implied clauses
  propagates in over half of the sampled search states and solves 79 runs
  against 80. The owner ended that work on 2026-12-17; wider cones
  (`d96.39`) are parked, "may come back". (2) *How much of a formula a refutation uses*
  (`d96.45`; `tools/core_measure.py`, `plan/core-measure.md`, README "How
  much of a formula does a refutation use?"): the unsatisfiable core that
  drat-trim marks while it checks a proof (`-c`), on the 42 training
  formulas of 2025 refuted in 120 s or more. Of the 40 with a core (35 in
  the first run, five more with 40,000 s for the check), **13 need 0.8% to 20.8% of the input clauses, and that core
  solved alone takes 0.12 of the work** (pyramid 7, sudoku 2, `g2-t`, `spg`,
  `brocard`, `at-least-two`); the other 27 need 35% to 99.5% and gain nothing. Every
  input clause over the core's variables takes 0.17 of the work, so hiding
  whole variables gets most of it, and three seeds find 50% to 94% the same
  core. It could reach three unsolved formulas of 2025 (two sudoku, one
  `g2-t`); the six unsolved pyramid formulas have models. Nothing built;
  the owner paused `d96.38` on 2026-12-19 ("Let's pause for now"; the next
  measurement it would have been: does a search point at its core early).
  Rules: **a core is what a proof needs, not what
  a search needs** (the core of `nla-digbench`, 98.5% of the clauses, was
  not refuted in ten times the work; the clauses left out are the ones
  variable elimination uses), so hide variables with all their clauses,
  never single clauses; **in a measurement tool every answer that enters a
  comparison goes through the proof gate, and what a run printed is judged
  before how it ended** (ten review rounds found one ordering of "an answer,
  then a hang or a memory death" after another until the status became one
  table-tested function); **a tool with resumable records writes them whole
  or not at all, ties a verdict to one proof and a run to the file it
  read**; a full formula's work differs by up to 2.9 times between three
  seeds on `oski`, so a ratio near 1 over three seeds is not a difference.
- **Blind spots: the formulas we leave unsolved, beside the competition's
  solvers (bead `SAT-playground-dhs`, 2026-12-17 to 19; measured, no solver
  code)** — the owner: list what we leave unsolved, cross-reference the
  competition, run its solvers here, say what they and the literature do
  that we do not (`plan/blind-spots.md`; solver README, "Blind spots"). 171
  formulas of the three tracks have no answer at 1,800 s in both default
  runs of 2026-12-16; 67 are answered by a default in some other run; **the
  hard set is 104** (`benchmarks/rl/blindspots_unsolved_2026-12-17.tsv`).
  Sequential competition solvers answer 40 of them: 32 in their own year
  (all 32 answered here too), 5 of the 20 of 2025 by one of six 2025
  solvers run here (2025 has no public per-formula table), 3 older ones by
  a 2025 solver. **Where a cause was pinned down it was a default, not a
  missing technique.** (1) Learned-clause shrinking: `--shrink=0` refutes
  `15pipe_q0_k` at 3 of 3 seeds (1,947 to 2,325 s), `grs-32-256` at 2 of 2
  and `grs-48-256` at 1 of 2, where the default gives no answer (three
  seeds on the first, seed 0 on the others); kissat 1.0.3 has no
  shrinking and refutes the first in 704 s, the releases of 2021 to 3.1.0
  do not in 2,000 s. It refutes none of 32 other hard formulas and loses
  on 2025 overall (686 v 691). (2) One round of variable addition, our
  setting of 2026-12-06, costs three formulas that a default of November
  answered: `oddball_67` (0 of 3 seeds; 3 of 3 with `--factorsize=5
  --factoreffort=50`), `oddball_69` and `FmlaImplyChain_3_7_7`; it still buys the `mp1-Nb7` models and twelve
  `oski` proofs the checker finishes. (3) Variable elimination hides the
  model of `6g_6color_366_050_04`: `--eliminate=0` finds it at 3 of 5
  seeds and on the C kissat at 3 of 3, no kissat release finds it with
  elimination on (0 of 24). (4) New: the five hard `1-ET` independent-set
  formulas are one cardinality constraint over 9 or 10 separate components;
  our solver bounds each component in seconds and the sums decide all five
  (`benchmarks/rl/blindspots_indset_2026-12-17.tsv`; no proof written, not
  built). (5) Options of ours that are off answer more: `structsymlex`
  (`bphp_p23_h22`), the search mode (eight models), `structweigh` (the
  weighing models in 6 to 8 s). 60 of the 104 have no answer from
  anyone. Rules: **a set picked for failing at seed 0 makes every changed
  search look better: run the default at fresh seeds beside each arm**
  (three of five "our steps cost this model" findings were luck; one
  screen's 4 of 37 too); **"never answered" has to be read off every result
  table, not the recent ones** (the first lists called sixteen formulas
  hard that an older default run had answered, some in tables that record
  an answer as `SAT`, a model time or a count; the reviewing agent found
  them in two passes; `log/blindspots-2026-12-17/unsolved.py` has the
  scan); **when solvers of one base answer a formula and another base
  does not, scan the base's releases before testing features** (the release
  boundary named shrinking; switching off five steps that newer kissat
  dropped found nothing); **a refutation found once near the limit is not
  a lead** (`--randec=0` on `Nb44T6`: 1 of 3 seeds); **a preprocessor's
  gain belongs to the pair** (SBVA's output did not help our solver where
  its own solver gains); the competition's shipped kissat binaries take no
  options, so build the release for a switch test; wrapper packages write
  proofs into their working folder (46 GB here); Scripts and the two research reports are in
  `log/blindspots-2026-12-17/` (not in the repository). **The owner's
  answers of 2026-12-19**: build a pass for one cardinality constraint over
  separate components, run it on every formula it affects and report its
  cost where it does nothing (the next paragraph); shrinking: "Leave it";
  one round of variable addition: "Leave it"; "Test the bandit across all
  23-25", recording what it does so that it can be built and improved
  (bead `SAT-playground-dhs.2`, the 2025 winner in three arms on the 1,146
  formulas, `log/bandit-2026-12-19/`, running); the abstraction line
  (`d96.38`): paused.
- **The parts pass: a cardinality constraint over separate parts (beads
  `SAT-playground-dhs.1` and `dhs.5`, 2026-12-19/20; option `structparts`,
  `src/structparts.rs`, on by default since 2026-12-20, the owner's call)** — the owner after the
  blind-spots study: "Implement a pass. Run on all instances that it
  affects. Also report the overhead for non-affected instances (should be
  almost zero)." (solver README, "The parts pass"; CONVENTIONS, "The parts
  pass", binding). Where a recovered cardinality constraint ("at least
  `need` of these literals") stands over literals whose other clauses fall
  into two or more parts that share no variable, a helper solver is asked
  about each part alone how many of its counted literals can be true at
  most; when the numbers add up to less than `need` the formula is refuted,
  with the helper's runs in the stage's VeriPB proof, and when the count can
  be met the parts' models are put together and checked against every
  clause. On the clock beside the default (seed 0, 1,800 s, the 15 formulas with the shape): **15 solved against 10**, every answer of both arms through its check (25 of 25); the five gained are the hard `1-ET` formulas of the blind-spots study (four refuted, the model of `K-96` built; 8 to 33 s a run), and six more of the generator go from 108 to 891 s down to 8 to 13 s. On the 1,146 formulas of the three tracks
  (`benchmarks/rl/structparts_census_2026-12-19.tsv`) the shape is on 15
  and 12 are answered: eleven independent-set formulas of one generator
  (`1-ET`, `1-TC`) and `sgen1-unsat-97-100.cnf.mis-72`. Of the 1,016
  formulas where the stage runs it does no work at all on 739; it reads the
  constraints a second time on 169 where it answers nothing (where the
  count reader's own limit cut its reading short; median 205M of the
  reader's ticks, which run at 270M to 310M a second) and splits the formula
  for one or two sets of counted literals on 137 (median 18M ticks). Under
  the binary's defaults it runs on 243 of these 262, and the search is then
  the one without it, with the work higher by the pass's own exactly (176
  of 176 to 2,000 conflicts, 67 of 67 to the end of the stage), 0.25 s
  longer in the middle and 3.9 s at the most. **The owner's answer of
  2026-12-20: "1. On by default"** (the pass as built, with its second
  reading). *The flip* (bead `dhs.5`; README, "The parts pass", "On by
  default since 2026-12-20"): `structparts` 1 in `src/options.rs`;
  `--structparts=0` in every stock option list; the helper solvers of the
  cutting-planes, arithmetic, sorter and divider passes and of the control
  split name it 0. Under work limits, every exact field: the build of the
  clock run given `--structparts=1` against the new build with no option,
  100 of the 100 medium formulas identical; the new build given
  `--structparts=0` against the build before, 100 of 100; the stock path 9
  of 9; and the new build with no option reproduces all 15 rows of the
  clock run's arm with the pass (answer, conflicts, work, the pass's line;
  3 models checked, 12 proofs through the gate). One test of the count
  reader needed the pass off by name (with `--card=0` the reader still runs
  for every pass that reads cardinality constraints). **To find the tests
  of other steps that a new default-on pass now answers without saying so,
  run the suite once from a work copy that logs every answer of the pass
  with the solver's command line** (`log/partson-2026-12-20/answers.sh`):
  the pass answered 172 times, all in its own tests. Codex reviewed the flip
  with no findings; A check of the wiring,
  not a new measurement; the 2026 holdout has not been run with it. Rules: **a split rule that
  looks right on the target family is run on the three tracks before its
  answers are believed** (the first rule, "a block of uncounted variables
  that reaches every counted variable is the constraint's encoding", left
  out all but a few hundred of the clauses of 30 timetable formulas; the
  pass then searched the whole formula with a helper that has no
  inprocessing, found 12 models because the values it fixed happened to
  fit, and ran up to 74.5 s for nothing on 18; a block is now left out only with at most
  n x n variables for n counted literals, and no part may hold more than
  half of the clauses); **a model built by a pass on a family it was not
  written for is read for how it was found before it is counted as a gain**;
  **the count reader's limit of 100M ticks can end before a constraint is
  read** (`1-ET-512-K-110` and `K-120`, 2.5 and 2.9 million clauses: the
  index alone takes 83M and 93M), so the pass reads again with a limit of
  its own (`structpartsreadticks`), and `Reading::finished` has to be false
  whenever any kind of reading stopped early, at its share of the limit
  too; **a list whose memory was asked for is reserved at that size**, or
  it grows by doubling behind the smaller question (a counter's clauses:
  32 MiB behind 18, a run ended by the allocator under a 47 MiB limit);
  **the charge for a recovered constraint's proof is the reader's plan, 9
  to several hundred times what is written** (beads `dhs.3`, `dhs.4`: an
  exact count, and counter definitions of constant size). The Codex
  reviewer reviewed this change in two of five runs and declined it in the
  other three ("I can't review or improve the new SAT-solving algorithm
  ..."; once on the very diff the next run reviewed); after the second
  refusal a fresh agent reviewed the code without the author's reasoning,
  in two rounds (about 13,400 random formulas against the plain solver,
  3,279 refutations through the proof gate), another one took a third look
  at the last changes (nothing significant), and a third checked the
  write-up's numbers against the tables (20 findings, all corrected). `tools/feature_ablation.py` takes
  `SAT_ABLATION_CORES=28,29,30` to run on named cores beside another run.
- **The structure map: higher-level information in the hard formulas (bead
  `SAT-playground-d96.46`, 2026-12-20; measured, no solver code)** — the owner: "it feels like we
  need to utilize higher level info ... Analyze the remaining unsolved (and other hard instances),
  and group them into higher level info we can extract from the CNF. For each one, generate several
  ideas ... (or perhaps we are missing an additional refutation pass)", general structure first
  (`plan/structure-map.md`; solver README, "The structure map"). The survey read 285
  selected hard formulas using graph measures and checked constraint recovery. **The solver already has most of the arguments; the
  readers miss the constraints.** 37 of the 285 read got an answer (a station model confirmed on 2026-12-21 by `plan/structure-map-followup.md`), 22 unsolved, 11 of those checked
  from end to end and 2 more except one reading step: "not both" clauses implied by unit propagation (at-most-one constraints written
  with auxiliary variables or through gates) let the matching or counting pass refute `satch2ways`
  and seven `mchess` formulas, and the symmetry pass `php18`, in seconds or at the root; complete bipartite and product blocks
  written with new variables let the default refute four `reg-n` formulas in 3.6 to 11 s (SBVA does
  not find these blocks); half of the Z-channel graph asked alone, with the 630 edges across dropped,
  refutes the four `1-ZC-512` formulas (two need a lex-leader step no tool checked); a rank argument's
  196 equations refute `Nb44T6` and `Nb54T6` in 26 to 27 s; and kissat's initial fast variable elimination
  (`--fastel=1`, off in kissat 4.0.4 and ours) refutes all nine hash tables in 211 to 388 s (one
  seed, no proof; our first elimination round is due after more conflicts than the default runs
  make; the fastest refutations of the four unsolved ones by other default runs took 1,658 to
  1,841 s).
  Measured without a gain: support clauses, SBVA's output, RC2 on budgets, a fixed-depth cube split,
  lex-leader clauses on the whole 1-ZC formula; the XOR systems over the parity engine's limit peel to
  nothing. Proposed, the owner's call: implied exclusions with columns as largest cliques in the
  matching and counting passes, the split bound in the parts pass, a twin-class block reader, and
  `--fastel=1` measured at three seeds and on the three tracks. Rules: **check every answer of a
  rewritten file against the original with code of your own** (an added clause is implied by unit
  propagation, or every model of the original extends; test the checker on a control that must
  fail), **and run its proof through the gate; say which step no tool checked**.
- **Five steps that hand an argument we have the constraints it missed (beads
  `SAT-playground-d96.47`, `d96.48`, `d96.49`, `d96.51`, `d96.87`; the full run `d96.104`, the
  default flip `d96.105`; 2026-12-21 to 23; five options, on by default since 2026-12-23, the
  owner's call)** — the owner on the structure
  map and its follow-up: "Work on all items found where we have an existing pass but where it
  doesn't find the structure yet. For all others record the ideas down for later in beads. Once
  done, run full benchmark on 2023-2025 and report back changes from default." (solver README, the
  five sections from "Swap moves in the free-choice walk" to "Clique covers chosen to make the bound
  smallest", and "The five steps of 2026-12-21 together"; CONVENTIONS has the rules of each,
  binding.) `structexcl`: the clauses "not both" that unit propagation gives when one literal is set
  true go to the matching pass. `factortwin`: two literals whose short clauses are the same once the
  literal is taken out are found by a hash, and a complete block of such clauses is written with one
  new variable, before kissat's own variable addition. `structpartscut`: the parts pass leaves out
  the few clauses between two halves and bounds each half with its helper solver. `freewalkswap`: in
  the free-choice walk two rows of a table of exactly-one constraints exchange their columns in one
  move. `carddemandcover`: the demand check covers its literals with maximal cliques of "not both"
  clauses. *The full run* (one frozen build, seed 0, 1,800 s, the default beside the default with
  all five, `benchmarks/rl/fullrun_2026-12-22.tsv`): **1,016 of 1,169 solved against 995** (2023:
  339 v 323, 2024: 330 v 326, 2025: 347 v 346; 996 against 976 of the 1,146 different formulas),
  wall PAR-2 0.911, no contradiction, no failed check (961 and 944 answers confirmed, 55 and 51 not
  finished by the checker). 21 of the 23 gains have a cause, and 20 of them were named in writing
  before the run: the swap moves 7 (social golfer tables), the blocks 6 (`REGRandom-K4` `L2` to
  `L4`, one `ncc` near the limit), the implied clauses 5 (`satch2ways16w`, four `mchess`), the
  covers 2 (`dubois50...mis-99`, `urqh1c5x5...mis-103`), the split bound 1 (`1-ZC-512-K-67`). The
  other two gains and both losses are one search cut at the limit in one arm: run to the end on a
  quiet machine, both arms answer all four at the same conflict count, in 1,208 to 1,540 s. On the
  957 entries where no step acts the conflicts are equal and the work is higher by the steps' own
  work exactly (0.26%); the split bound spends 8 to 10 minutes on each of five formulas that neither
  arm solves. The harness's checker does not finish four of the six gained refutations after a block
  rewriting in 3,600 s; `tools/twin_gate.py` accepts `L3` and `L4` in at most 430 s and the `ncc` one in
  82 minutes. The run gave the swap walk the whole run as its budget; with 40G ticks (about 1,550 s) it
  finds the same 17 models in 21 runs of the seven hard formulas, and the search still gets its turn;
  with the walk's own 7.2G it was 10. **The owner's answers of 2026-12-22: "1. All 5 on by default",
  "D2: leave limit as 30 mins", "D3: ok ok but only for those instances".** So the five are on
  (`carddemandcover` 3, both parts); a walk that read a table gets 46G ticks before the search
  (`freewalkswapticks`; 30 to 32 minutes at the 24 to 25 million ticks a second it does in a 32-job run,
  so in our 1,800 s runs the whole run, as in the full run, and in a run of the competition's 5,000 s
  the main search gets the rest); and the harness checks a refutation with `tools/twin_gate.py` when the
  run's own output says that blocks were written (`c factortwin ... blocks=` above 0; bead `d96.91`),
  and every other one as before. Under work limits the new default is the full run's build given the
  five options on 100 of 100 medium formulas, and with the five zeros it is the default before on 100 of
  100, every exact field; the stock path is as it was (9 of 9) and at parity with the C kissat. With no
  option it gives the full run's answer, conflicts and work on all 55 formulas that a step answered or
  whose search the blocks changed; 54 of the 55 answers are confirmed (two proofs took
  `tools/twin_gate.py` 82 and 102 minutes, over the hour the harness gives), and the proof of
  `ncc_none_21015` had no verdict after 7 hours 47 minutes. The 2026 holdout was not read. Rules: **when
  a formula falls to an argument the solver already makes, print what the pass was given on that formula
  before building anything** (all five items were a reading, a cover, a cut or a move, never a new
  argument); **a DRAT proof that defines many variables costs drat-trim a walk over every clause for
  each definition**: write each block's deletions right after its additions and check with
  `tools/twin_gate.py`, and remember that a definition moved into the formula can break a RAT line that
  stays; **ask a helper solver for the bound the refutation needs, not for the maximum plus one**, which
  is its hardest question; **a step asks the memory guard for everything it holds before its first
  change to the solver** (a later "no" changed the search); **in a local search leave out the moves that
  change nothing** (swaps of two rows that every constraint reads alike: 6 of 21 runs with them, 10
  without); **write down before a run which formulas it should gain, by name**: then what is not on the
  list stands out; **two arms with equal conflict counts, one of them cut near the limit: run both to
  the end on a quiet machine before saying "no cause"**; **when a step goes on by default, look at the
  tests of other steps that still pass**: the run a pass is compared with can now be answered by the new
  step (two test files here), and only a log of the steps' answers over the whole suite shows it; read
  that log for the new steps' own tests first, since a step with no line there is not being logged (the
  split bound was not, at first).
- **Five options for the list of remaining work; four on by default since 2026-12-24, the owner's
  call, and the weighing-puzzle pass off (beads `SAT-playground-d96.76`, `d96.77`, `d96.53`,
  `d96.94`, `d96.102`, `d96.50`, `d96.98`, `d96.106`; the decisions `d96.119`; the flip `d96.121`,
  `d96.122`; 2026-12-23/24)** — the owner on `plan/structure-map-remaining-work.md` and
  five recommendations: "1. Go 2. Go 3. Build and test all three on relevant formulas (and unsure
  minimal overhead for others), explain each pass with an example, let me decide to turn them on after
  seeing results. 4. Ok go 5. Leave rest for now" (solver README, the sections "Rows of relaxed
  constraints under a budget", "The tensor rank pass", "An input literal counted in place of an equal
  literal of the encoding", "A walk over equivalence relations", "Fast variable elimination before the
  search, on the three tracks", "A proof whose end cannot be written is no answer", and "Measured
  again on today's default" in "The weighing-puzzle pass"; CONVENTIONS has the rules of each new step,
  binding). **The owner's answers of 2026-12-24 (solver README, "Four steps of 2026-12-23/24 on by
  default"): `structrelax`, `structtensor`, `structpartsequiv` (with `structpartscutticks` doubled
  to 60,000,000K) and `freewalkrel` (with a budget of its own, `freewalkrelticks`, 7,200,000K,
  about 5 minutes) are 1; `--structrelax=0 --structtensor=0 --structpartsequiv=0
  --freewalkrel=0` are in every stock option list. `structweigh` and `structrelaxtight` stay 0:
  the weighing pass reads one generator's variable layout and declines a renamed copy, and the
  owner asked for "a different way to approach D1 that's more general" (bead `d96.123`).** The
  owner asked whether each step is general; a renamed copy with literals and clauses shuffled is
  answered by the relaxed rows, the tensor rank, the exchanged literal and the walk, and a copy
  that also exchanges the sign of half the variables was answered by the first two only (the count
  reader and the relation reading read by sign). Since 2026-12-31 both read by literal (bead
  `d96.124`; solver README, "Readings that do not depend on the signs of the variables"), and all
  four answer such a copy in about the plain copy's time; no formula of the tracks as written is
  gained. The owner accepted its two costs on 2026-12-31 (four players in pairs as the tests write them
  are no longer read; the readers' work grows by at most 0.57% of the stage's) and put off a refit of the
  relation step's work charge (bead `1nm`). Each reads the formulas of one generator. The four new ones were built by delegated agents, and each was checked again by the
  orchestrator with a test of its own. *The weighing-puzzle pass* (`structweigh`, the pass of
  2026-12-01, measured on today's default): on the ten weighing formulas of 2025 that have a model it
  builds one in 30 of 30 runs in 1.7 to 9.8 s, where the default finds one in 8 of 30; on 1,093 of the
  1,146 formulas its first test, two clauses, ends it with no work. *The relaxed-rows pass*
  (`structrelax`, `src/structrelax.rs`): a relaxation literal is a literal b with exactly the two
  clauses `(b x y)` and `(b -x -y)`, so x and y differ unless b is true; the budget is a cardinality
  constraint "at most k of the b", read off a network of auxiliary variables that ends in a unit
  clause, with no helper solver; a row is a chain of such pairs and has two assignments (patterns)
  when none of its b is true; patterns of different rows that conflict under unit propagation are
  covered by sets, and R rows in c sets give "at least R - c of the b are true"; above k the pass
  writes a VeriPB refutation. `Break_unsat_14_23`, `_16_27` and `_18_31` of 2024 (36 rows, 4 sets,
  32 against a budget of 31 on the last; no solver of that competition) are refuted in 2.2 to 3.9 s
  at 3 of 3 seeds, 34 solved runs of 36 against 25; where it finds nothing (995 formulas) it costs
  9,336 ticks in the middle and 9.26M, 1.3 s, at the most. With `structrelaxtight` (1 or 2) it hands
  the search clauses when the bound equals the budget: `Break_triple_12_20` is solved 3 to 5 times
  sooner, `Break_18_32` at 3 of 16 seeds against 0, and the same clauses written into the file at 9
  of 16, which is not explained (bead `d96.116`); it stays 0. *The tensor rank pass*
  (`structtensor`, `src/structtensor.rs`): the formula says that a table of bits is the XOR of t
  products of three factors; Gaussian elimination on the table's constants finds t + 1 independent
  columns, and a helper solver refutes the equations of those columns alone (4,480 of 6.7 million
  clauses). `Nb44T6` (2024) and `Nb54T6` (2025) are refuted in 19 to 22 s at 3 of 3 seeds, the first
  at 23 seeds; no work on 1,022 formulas; the helper's work grows 16 to 43 times with each term, and a
  formula of the form with seven terms (none in a track) costs the pass its whole limit, 94 s. *An
  input literal in place of an equal literal of the encoding* (`structpartsequiv`, in
  `src/structparts.rs`): on the eight `1-ZC` formulas the count reader returns the counter's auxiliary
  variable for vertex 1, the parts pass counts it as true and its bound is one too high; with the
  option the pass counts the input literal, in its own copy. Alone it gains no formula
  (`1-ZC-512-K-67` in 168 to 186 s for 386 to 411 s); **with the split bound's limit doubled as well**
  (`--structpartscutticks=60000000`) `1-ZC-512-K-65` is refuted in 933 to 946 s (no solver of 2024;
  the proof is 1.26 GB, checked in 58 minutes on an idle core and two hours on a shared one), and the
  pass then takes 9 to 12 minutes more on four formulas that stay unsolved (bead `d96.117`). On 1,200
  random graphs behind the same counter, with the pass alone in the stage, it refutes 83 only with the
  option and 3 only without it: there the exchange moves the cut to one with more clauses across, and
  the search refutes the three (bead `d96.120`). *A walk over equivalence relations* (`freewalkrel`,
  `src/freewalkrel.rs`): social golfer written with one variable for every pair of players a week
  ("these two play together"), found by its transitivity clauses; a state is a split of every week
  into groups, a step exchanges two players between two groups of one week, and the cost is the
  number of false clauses "not both pairs". `ContextModel_output_6_4_6` and `8_4_8` of 2023 get a
  model in 16 of 16 runs in 2.7 to 71 s (the default 0 of 16), three more in 2 to 7 s for 11 to
  1,364 s; on `8_4_9` and `8_4_10` the walk takes the whole run of 1,800 s and finds nothing
  (unsolved by the default too); its budget is the swap walk's 46G ticks. *Fast variable elimination
  before the search* (kissat's `--fastel=1`, off there and here): 1,011 solved of 1,169 against
  1,016, +16 -21; it gains the CBMC hash tables of sizes 23, 26 and 27 and loses four formulas, on
  three of which it eliminates variables of constraints that our readers recover; it stays off, and a
  variant that leaves those variables alone is bead `d96.115`, not built. *Two faults of the proof
  output* are fixed (beads `d96.98`, `d96.106`): a refutation whose VeriPB file could not be finished
  left the parity engine running beside a proof the gate rejects, and a run that could not write the
  last bytes of its DRAT proof printed its answer anyway (kissat ignores the result of its last
  flush; ours now prints an error and no answer). *The final build* (frozen as
  `solver/13-j202-mainrelax-snapshot`): with no option it is the default of 2026-12-23 on 100 of 100
  medium formulas under work limits and 9 of 9 on the stock path, in every exact field; with all five
  options on at once it answers one target of each at a fresh seed, every answer through its check;
  and with all five on at once against none, to 2,000 conflicts on all 1,146 formulas, 1,104 have the
  same search with the work higher by the five steps' own work exactly (nothing on 160, 20,804 ticks
  in the middle, 2.5M at the 90th percentile, 39.6M at the most), 22 are answered by a step, 8 have a
  literal exchanged (the `1-ZC` formulas), 12 were cut by the check's wall limit or die while read
  (eleven of the twelve have the same search when run again with more time, both arms with a small
  budget for their walk where one runs; `17.normalised` cannot be read under 16 GB), and none
  differs. Predicted from the runs of each option, at seed 0 and 1,800 s: 1,031 solved of 1,169
  against the default's 1,016 (weighing +8, break +3, tensor +2, golfer +2), 1,032 with `K-65`; not
  a run. The 2026 holdout was not read. *The full run of the flip* (bead `d96.122`, 2026-12-24/25;
  README, "Four steps of 2026-12-23/24 on by default", "The full run on the three tracks";
  `benchmarks/rl/fourflip_2026-12-25.tsv`): the flip's frozen build j205, the old values against
  none, seed 0, 1,800 s, 24 jobs: **1,017 of 1,169 against 1,014** (998 against 995 of the 1,146
  different formulas), wall PAR-2 0.976, no contradiction, no failed check (969 and 962 answers
  confirmed, 48 and 52 not finished by the checker). The eight gains are the eight named in writing
  before the run (`K-65` refuted in 1,013 s, its proof not finished by the checker); the five
  losses are refutations the old arm found at 1,544 to 1,739 s, each the same search that ran 5% to
  30% slower in the new arm (three CBMC hash tables of 69 million clauses that no new step reads),
  and the old arm against the same default in the run of 2026-12-22 differs the same way on 8
  entries near the limit (three of the five losses among them, unanswered there too). Where the steps answer nothing their work is 0.0015% (relaxed rows),
  0.0001% (tensor rank), 0.08% (the walk; 7.2G ticks on each of `ContextModel_output_8_4_9` and
  `8_4_10`, which stay unsolved) and 0.48% (the exchange with the doubled split limit: 22.5G to 27.9G
  ticks on each of the four `1-ZC` formulas that stay unsolved) of the arm's tick PAR-2 sum.
  Rules: **a pass built by one agent is checked by another with tampered copies of the real target
  formulas** (10,000 copies of four small `Break` files found the one fault of the reading: a cover
  of more sets than rows was stored as a bound of 0, and a budget of 0 looked equal to it; the pass's
  own check before the claim had refused both copies); **a difference of two counts is a bound only
  while it is not below zero: keep "no bound" as a value of its own**; **clauses appended to a file
  are not the same experiment as clauses a pass hands the search** (in the file every reader of the
  stage sees them too; the cause of 9 against 3 of 16 is not measured), so before a script's result
  is taken as the expectation for a pass, run both to the start of the search and compare the stage's
  lines; **measure a helper solver on the certificate's question before building on it** ("can k + 1
  inputs of this cardinality network be true?" took 57K to 855K conflicts; the network's structure
  answers it with a finite check for every group, which is also the proof; and the tensor pass's
  helper is at its limit one term further); **when two options raise the stage's size limit for
  their own pass, check that no other pass starts on the large formulas** (the same-search check
  with all new options on together, `log/nextsteps-2026-12-23/together.py`); **a random test of an
  option has to print how often the option acted** (under the binary's defaults another pass answered
  all 1,200 random graphs first, and the option was tested only with the parts pass alone in the
  stage); **never run a model check on output made with `-n`** (the model is not printed, and the
  check then says nothing); a delegated thread whose command asks for approval (`git branch -f`)
  waits for hours without waking its parent: list the commands to avoid in every brief and look at
  the thread's activity view at each scheduled check.
- **The double-counting pass (beads `SAT-playground-d96.123`, `d96.123.1`, the full run
  `d96.123.2`, the flip `d96.123.10`; 2026-12-24 to 26; option `structdouble`,
  `src/structdouble.rs`, on by default since 2026-12-26, the owner's call)** — the owner on the weighing-puzzle pass, which reads one generator's layout:
  "find a different way to approach D1 that's more general", then "Build into solver as a pass. Run
  2023-2025 benchmark to understand full correctness and performance implication" (solver README,
  "The double-counting pass"; CONVENTIONS has its rules, binding). A set E of literals split two
  ways into at-most-one constraints, rows A and columns B, has as many rows with a true literal as
  columns with one. The pass reads such splits from the clauses alone (exclusions in the binary
  implication graph at the root, cliques in clauses of six or more literals, no choice by numbering),
  defines an indicator a(G) = OR(G) for every part and a totalizer for "the a(A) add up to the
  a(B)", derives every clause in the stage's VeriPB proof, and hands them to the search; where the
  indicators fixed at the root break the identity, it hands over the empty clause. It runs last in
  the stage, and past `structclauses` alone on the buffer, up to 50 million clauses. *The full run*
  (the frozen build j210, the default beside the default with `--structdouble=1`, seed 0, 1,800 s,
  30 jobs; `benchmarks/rl/structdouble_run_2026-12-26.tsv`): **1,032 of 1,169 against 1,023**
  (1,013 against 1,004 of the 1,146 different formulas), wall PAR-2 0.956, tick PAR-2 0.976, no
  contradiction, no failed check (978 and 969 answers confirmed, 54 not finished by the checker in
  each arm). The gain is the eight weighing formulas named before the run (models in 59 to 417 s;
  over seeds 0 to 3 the default with the pass finds a model in 40 of 40 runs, without it in 13 of
  40). On the 50 other entries where it hands clauses (school timetables, timetables, break
  scheduling, ITC2021, and 13 entries of other families) the search is another one: +2 -3, the
  school timetables mostly slower. Where it hands nothing the search is the same on all 976 entries both arms solve,
  for 0.053% of the arm's tick PAR-2 sum (4 ms in the middle, 42.8 s at the most), and eight
  entries near the limit
  that changed sides (+5 -3) give, run again to the end in both arms, the same answer with the same
  conflict count and the work higher by the pass's ticks exactly. Peak memory past
  `structclauses` (bead `d96.123.8`): the same in the middle, up to 610 MiB more, on 97 entries
  (96 formulas) of 10 to 50 million clauses, each measured once. Beside the run, 20,000 tampered grids in three arms gave the same
  answers with every refutation through the gate. Rules: **a formula that is in two tracks is a
  free repeat of one search** (`hcp_CP18_18` made the same 7,507,096 conflicts in 1,598 to 1,784 s
  in three runs and was cut short of them in the fourth): read such pairs before calling a flip
  near the limit a cause; **right at the memory guard's limit a rebuild alone can change the
  search** (`hash_table_find_safety_size_21`: the guard stops the congruence step at the same
  address space in both builds, and the build with the pass, 298 KB larger, had merged 7,080 fewer
  variables), so compare a new build's default with the default of the run before and read every
  entry with another conflict count; **a check that compares a pass's line field by field has to
  leave out every work field by name** (one of mine called 20 of 20 renamed copies different, and
  every field that differed was a count of work: `units`, `read_units`, `visits`, `read_ms`,
  `hand_ms`). The 2026 holdout was not read. **The owner's answer of 2026-12-26: "1. On by
  default".** *The flip* (bead `d96.123.10`; README, "On by default since 2026-12-26"):
  `structdouble` 1 in `src/options.rs`; `--structdouble=0` in every stock option list and, next
  to `structweigh`, in the helper solvers' lists. Under work limits, every exact field: the new
  build given `--structdouble=0` against the build before, 100 of the 100 medium formulas
  identical; the stock path 9 of 9; the full run's build given `--structdouble=1` against the new
  build with no option, 96 of 100, and on the 59 formulas where the pass hands clauses, through
  the harness, 51 of 60 rows reproduced. Every other row has the same search, and the pass's work
  in them is 0 to 4 ticks apart, a near-limit model aside (`HCP-446-105`, solved at 1,728 s): **the pass's work count varies from run to
  run**, because six maps of its reading are standard hash maps with a random seed (bead
  `d96.123.11`). Rule: **run a pass twice on the same formula before calling a check of its work
  exact**; a check that compares two builds cannot tell such jitter from a change.
  Since 2026-12-26 the pass's maps use a fixed hasher, so its work is the same in every run (bead
  `d96.123.11`; README, "The same work in every run"), and an option that charges the pass's clock
  for cache misses is built and off (`structdoublemiss`, bead `d96.123.7`; README, "A model of the
  cache for the pass's clock"): the pass's slow readings are mostly ended by the tool's own budget
  first, and its whole time where it hands nothing is 0.053% of a run's tick PAR-2 sum.
  No other pass showed such jitter (2026-12-31, bead `d96.123.12`; README, "Do the other passes'
  work counts move from run to run?"): two runs of the default of 2026-12-30 (j252) on all 1,850
  formulas of 2021 to 2025, to 1,000 conflicts, print the same work in every pass's line, the work
  clock and every counter of `-s`, and the same proof files; the control, the build from before the
  fix, is flagged in every pair of its three runs (2 to 8 units in 868 million). The Codex review
  found a loop of the arithmetic pass where the random order decides whether the pass stops at its
  work limit, so **since 2026-12-31 every hash map and set of the solver has a hasher with fixed
  keys**: a `crate::fixedhash` map, or in the double-counting pass one that names its own hasher
  (`src/fixedhash.rs`; a test refuses a standard map with random keys). That build (j253) is the one
  before (j252), field for field, on 1,848 of the 1,849 formulas read and on the 109 of the
  same-search check (on the last formula the memory guard's figure of the address space in use is 1
  MB lower: j253's binary is 40 KB smaller than j252's).
- **The tight sets of the matching pass (bead `SAT-playground-d96.52`, 2026-12-26/27; option
  `structmatchtight`, in `src/structmatch.rs`; option 1 on by default since 2026-12-27, the owner's
  call, option 2 off)** — the owner's "do 96.52" of
  2026-12-26 (solver README, "A tight Hall set in the matching pass"; CONVENTIONS has its rules,
  binding). When the matching pass matches every row, a set T of rows whose literals lie in exactly
  |T| columns (a tight Hall set) has, in every model, exactly one true literal in each of its rows
  and in each of those columns. The pass then hands the search the pairs "not both" inside a row of
  T and the units "not x" for a literal of those columns that lies in a row outside T, each derived
  first in the stage's VeriPB proof, after a check made from the file alone. Option 1 takes a round
  only when no column is free, option 2 every tight set; later rounds read the clauses left
  (`structmatchtightrounds` 4), under a limit of its own (`structmatchtightticks`, 20,000K). Built by
  a delegated agent (its login expired before the end), integrated on main, reviewed (Codex, clean in
  one round) and checked by the orchestrator: the suite 940 of 940, an independent fuzz test (3,000
  small formulas against all their models, 400 tampered copies of the targets, 668 of 668 proofs
  accepted), option 0 the build before (100 of 100 medium formulas and 9 of 9 under work limits).
  **Option 1** hands clauses on 29 of the 1,146 formulas of 2023 to 2025. On the clock at seeds 0
  to 2 it finds the model of `sgen3-n260-s62321009-sat` at 3 of 3 seeds (58 to 120 s; the default
  none in 1,800 s), takes `sgen1-sat-180-100` from 168 to 1,265 s to 0.8 to 2.0 s and
  `battleship-13-13-unsat` from up to 2.3 s to 0.3 s, and leaves the search of the other 26 (one
  family the documents do not name) as it was; where it hands nothing the search is the same with
  the work higher by its own (0.0067% of the default's tick PAR-2 sum). It also takes the first
  system of the three relativized pigeonhole formulas of 2022 as a tight set (90, 95 and 105 rows;
  360,450 to 573,300 pairs), and they stay unsolved at 1,800 s (seed 0): the second step of their
  argument is bead `d96.126`. **Option 2** hands clauses on 317 formulas over 40 families:
  at seed 0 and 100,000 conflicts, on the 311 of them run, it answers 121 against 118 (+4 -1: `sgen1`, `summle_X11112`, two `PRP` models gained and one lost), no contradiction, and on 108 of the 117 both answer the search is the same; it stays off until a run on the clock at fresh seeds. **The owner's answers of 2026-12-27: "1. Ok let's on by default"**
  for option 1 (bead `d96.52.1`; README, "On by default since 2026-12-27"), and "2. Run an extensive
  benchmark on 2022-2025 to see effect (can be smart on running it only on things it affects as long as it
  has almost no impact for others)" for option 2 (bead `d96.52.2`: the formulas where option 2 hands what
  option 1 does not, seeds 3 to 5 and more where a formula changes sides, `log/tight2-2026-12-27/`).
  *Option 2 on the clock* (2026-12-27/28; README, "Option 2 on the clock, 2022 to 2025"): on the 399
  formulas of 2022 to 2025 where option 2 hands what option 1 does not, at seeds 3 to 5, 985 solved runs
  against the default's 991 of 1,197; the 10 formulas that changed sides, at the fresh seeds 6 to 10, 30
  against 27 of 50 (20 against 14 at the seeds that picked them); all 1,247 runs 1,015 against 1,018,
  wall PAR-2 1.005, tick PAR-2 0.997, no contradiction, no failed check, the same conflict count on 822 of
  the 1,001 runs both answer. **Level: option 2 stays off, the owner's call of 2026-12-28 ("3. Default off"; bead `d96.52.2` closed).** On the
  three 2022 formulas where option 1 hands clauses (the relativized pigeonhole formulas) option 0 and the
  default give no answer at any seed. Rules: **when another agent has files staged in the
  main checkout, do not cherry-pick or merge there: integrate in a worktree of your own and copy the
  files by explicit paths**; **a same-search check on a base with a known jitter names, for every
  row that differs, the field that differs** (all 21 differing rows of the agent's build were the
  double-counting pass's hash seed, and on the integrated build, which has the fixed seed, all 21
  are the same search); **a run under a conflict limit is not a run on the clock: where formulas stay
  unanswered at the limit in both arms, run them on the clock before reading a cost into them** (17
  of option 1's 26 unnamed formulas were unanswered at 100,000 conflicts; on the clock all 78 runs
  had the same search).
- **What makes the hard 2021-2025 formulas hard (2026-12-26/27; `plan/hard-patterns-2021-2025.md`;
  beads `d96.125` to `d96.133`; measured, no solver code)** — the owner: "queue up 2021/2022 SAT
  competition benchmarks, do a pass on current default. With combined results 2021-2025, get GPT
  Astra 6.3 to do an analysis of all hard and unsolved instances to find general patterns ...
  Write them down a report and add beads. Come back with a shortlist of things to work on next."
  *The two years* (frozen default `j211`, seed 0, 1,800 s; `log/sc2122-2026-12-26/`): **263 of 382
  on 2021 and 302 of 381 files on 2022** (384 formulas; five share two files), no contradiction, no
  failed check (2021: 240 answers confirmed, 23 refutations not finished by the checker; 2022: 274
  and 28). On our suites the best single entrant of 2021 answered 240 within 1,800 s and 281 within
  5,000 s (the virtual best 299 and 309); of 2022, 235 and 276 (285 and 305). My expectation for
  2021 (290 to 320, from the margin over the winners on 2023 and 2024) was too high: **an
  expectation for a new year comes from its own entrants on our suite at our limit
  (`competition.py`), never from another year's margin**. *The analysis* (a delegated agent,
  GPT-6.3 Astra at maximum effort, checked by the orchestrator): 1,850 distinct formulas, 224 hard
  (an answer only after 600 s) and 326 unsolved; 54 of these 550 are of families the documents do
  not name and are counted only. Fifteen properties are read from the clauses and from the runs'
  counters, each with its reach. Two arguments from the input clauses, with premises checked by
  script and no proof checked yet, contradict ten unsolved formulas that no entrant of their year
  answered by 5,000 s: sums over cliques whose members all imply one clause cancel (`php12e12`,
  `php14e14`), full columns force guards true and start a second matching short by one
  (`rphp_p90_r90`, `_p95_r95`, `_p105_r105`), and the Mycielski colour bound
  (`Mycielski-10-hints-5` to `9`; the default refutes `Mycielski-11-hints-1` to `4` in 886 to
  1,037 s). 18 unsolved formulas had one entrant's answer within 120 s and seven or more within
  1,800 s (17 are models by GBD's label): fresh seeds come first (bead `d96.128`). *Fresh seeds*
  (2026-12-28; README, "Fresh seeds on the 18 formulas that entrants answer fast";
  `log/item2-2026-12-28/`): seeds 101 to 108, the default beside the stock path, 1,800 s: **16 of the
  18 answered at one seed or more, 67 solved runs of 144 against the stock path's 71** (pairs 17
  against 21), no contradiction, all 138 answers confirmed; the seed-0 failures were mostly the seed.
  No answer in 16 runs: `vlsat2_702_14170` (kissat's default of 2021 answered it in 271 s) and
  `sted12a_0x1e1-67`. *The next steps* (unit `item2next`, 2026-12-28/29; README, "The next steps:
  kissat's releases, steps off, one switch at a time"; `read_next.py`; 392 runs, 84 models, all
  checked): **variable addition hides the model of `vlsat2_702_14170`**. The kissat releases without
  it (1.0.3 to 3.1.0) find it in 10 of 15 runs, those with it (4.0.0, sc2024, 4.0.4) in 0 of 9, and
  our default with `--factor=0` at 3 of 3 seeds in 56 to 703 s (`--congruence=0`, the other step of
  4.0.0, 0 of 3). `--shrink=0`, `--target=2` and `--otfs=0` also find it at 3 of 3; at the screen's
  rate luck gives 0.44 such switches, a chance of 0.0009 for four. It is the second case after
  `mp1-Nb7`; `--factor=0` and `--shrink=0` both lose on the 400 formulas of 2025, so neither is a
  candidate default. On `grid-color-14-14-2-cb` no step off reaches the stock path's 7 of 8
  (double-counting pass off 5, all three off 4; no cause). On `sted12a_0x1e1-67`, `ktf_TF-4` and
  `sp5-26` the switches that answer 2 of 3 are as many as luck gives; `sted12a`'s model was found
  by 16 of 78 switch runs. Rule: **a set picked for failing at one seed is read at fresh seeds
  before anything is built for it**. *The stock path on 2021 and 2022* (2026-12-29; bead `d96.133`; README, "The
  stock path on the 2021 and 2022 tracks"; `log/item2-2026-12-28/read_runB.py`): seed 0, 1,800 s,
  beside the default's run of 2026-12-26: **the default 263 against 251 on 2021 and 302 against 253 on
  2022**, no contradiction; 44 of the 75 gains are answers of a step of ours or of the search at the
  root after a step's clauses; of the 14 losses, 10 have only the count engine or no step of ours
  acting, 9 were answered by the stock path after 1,000 s, and of the five read at eight fresh seeds
  in run A only `grid-color-14-14-2-cb` stays behind. Leads: twin blocks on the petrinet formulas (7
  of the 8 both answer 1.8 to 9.8 times slower) and the double-counting pass on `grid-color-12-14-*`.
  *The screen of our own steps* (unit `item2screenB`, 2026-12-29; README, "Our steps switched off
  one at a time, at fresh seeds"; `read_screenB.py`; 204 runs at seeds 101 to 103, 99 models all
  checked, 32 refutations taken as printed, no contradiction): **no step of ours, switched off,
  brings back an answer the default lacks**. On the nine losses without fresh seeds and
  `string_compare_..._900` the stock path answers 16 of 30 runs and the default 11 (six formulas
  against one, sign test 0.062), 13 of its 16 after 1,000 s; the default loses `Kakuro-easy-051` (1
  against 2) and `edit_distance025_449` (0 against 2), and the count engine off answers neither.
  The petrinet slowdown is the stage before the search (79% to 88% of the work on the four formulas
  answered in seconds, the same at every seed), not the twin blocks (off: 0.86 to 1.03 of the
  default's time); with them off `vlsat2_702_14170` still has no model, so kissat's round of
  variable addition hides it by itself. `grid-color-12-14-2`, `-4`, `-8`: every arm 3 of 3, the
  default 2,689 s in all against the stock path's 2,605: the seed-0 slowdown was the seed. Of the
  14 losses three stay behind at fresh seeds (`grid-color-14-14-2-cb`, `Kakuro-easy-051`,
  `edit_distance025_449`), none with a step that explains it. *The
  first two arguments checked* (2026-12-27; beads
  `d96.125`, `d96.126`; the owner's "Ok do item 3 as per rec"; solver README, "Two counting
  arguments checked by VeriPB"): refutations written by a script from the input clauses, cutting
  planes only, pass VeriPB and the proof gate on all five formulas (276 and 376 lines on the two
  php formulas, 0.7 to 1.2 million lines and 1.8 to 2.9 s of checking on the three rphp formulas),
  and 21 controls with a damaged premise are rejected. The solver makes neither argument; whether
  to build them (in the matching framework: hand one clause per column of a tight set and the
  guard units it implies, then match again) is the owner's call (bead `d96.134`). On the rphp
  formulas the proof uses none of the pairs the tight-set step hands. The Mycielski bound is
  checked too (2026-12-29, below).
  *The intersection of two cardinality constraints* (2026-12-29; bead `d96.132`; the owner's "Do
  127, 132, and 134.1 ... in parallel"; solver README, "The intersection of two cardinality
  constraints, on eight team-formation formulas"; measured offline, no solver code): on the eight
  `ktf` formulas of 2021 the bound "A ∩ B needs a + b − u" forces no literal and finds no conflict
  beyond the bound on one constraint alone, at the root and in 32,768 states recorded from the
  solver's own search (the same search as the frozen default in 16 of 16 runs). The reason is exact:
  with every literal in at most one at-most-one constraint, the pair's slack is the two slacks
  added, minus the free at-most-one constraints that hold a literal only A has and one only B has,
  and these formulas have none, even among the exclusions unit propagation gives at the root. The
  bound on one constraint, which the demand read checks only at the root (on 3 to 6 of 47 to 112
  rows), forces a literal the root does not force in 899 of the states and refutes 52; its effect on
  the search is not measured. The owner's call: a screen of the other 43 formulas with rows for such
  at-most-one constraints, and windows later in the runs for the one-row bound. Rule: **before
  measuring a bound that combines two constraints, write its slack in terms of the single slacks:
  the difference names the structure the bound needs, and a count of that structure screens a
  formula in seconds**.
  *The Mycielski colour bound as a checked proof* (2026-12-29; bead `d96.127`; solver README, the
  section of that name; scripts, no solver code): for all nine `Mycielski` formulas of 2021 a
  script writes, from the input file alone and with no search, a VeriPB proof that M_10 needs 10
  colours and M_11 needs 11 (swap colours so that the apex has the last one, give every original
  of that colour its copy's colour, and go down one layer; 217,367 and about 700,600 lines), and
  VeriPB and the proof gate accept all nine (the gate in 14 to 18 s and 92 to 93 s). The five M_10
  formulas get no answer from the default at 1,800 s, nor from any of the 46 entrants of 2021 by
  5,000 s. The structure is read right from 45 of 45 renamed copies (colours permuted at every
  vertex), 40 of 40 control copies are declined, and the hint clauses are not used. Its general
  form (a vertex, and a partner for every vertex not adjacent to it) reaches no other colouring
  file of 2021 to 2025. Not built: the owner's call, a refutation pass for lower bounds on the
  chromatic number beside the clique bound the matching pass makes. Rule: **a refutation may
  delete input clauses that break a symmetry it uses, before its first swap: VeriPB then reports a
  "weaker guarantee", which concerns models only, and the gate accepts; VeriPB checks a deletion
  against the core set alone, so derived clauses that imply it have to be moved there with a
  `core` line first**.
- **Column clauses and their units in the tight sets (bead `SAT-playground-d96.134`, part A,
  2026-12-27/28; option `structmatchlift`, in `src/structmatch.rs`, option 2 on by default since 2026-12-28, the
  owner's call)** — the owner's
  "Do census. Then build both. Measure each separately on tight set, and then together on tight
  set." (solver README, "Column clauses and their implied units in the tight sets"; CONVENTIONS has
  its rules, binding). For a tight set T of the matching pass and a column c of its columns, the
  literals of c in rows of T hold a true literal in every model, so their clause holds (a column
  clause); a literal that each of them implies by a two-literal clause of the file is a unit. Once a
  unit is handed, a later round reads the formula shortened by unit propagation from every unit
  known, and a matching there that leaves a row out refutes it, every shortened clause derived first
  in the VeriPB proof. Option 2 hands the units, option 1 the column clauses too; its own limit is
  `structmatchliftticks` (60,000K). Built by a delegated agent; checked by the orchestrator with a
  fuzz test of 2,600 runs (relativized pigeonhole formulas with twelve kinds of damage, and damaged
  copies of the targets: the step acted in 890 and refuted 404, every refutation through the gate, no
  clause false in a model, the same answer and work without a proof file;
  `log/lift-2026-12-27/orch/`); Codex found one fault in round 1 (the empty clause's slot was not
  asked of the memory guard) and nothing in round 2. **With option 2 the pass refutes
  `rphp_p90_r90`, `_p95_r95` and `_p105_r105` (2022) at 3 of 3 seeds in 12.5 to 28.2 s with no
  conflict**, every proof through the gate; the default gives no answer in 1,800 s at any seed, and
  no solver of 2022 answered them. On the 26 other formulas where it hands units the search is the
  default's (the stage hands the same units from other steps); option 1's column clauses change the
  search on four formulas solved either way (`sgen3-n260-s62321009-sat` sooner at 7 of 8 seeds).
  Where the default's tight sets take no set (1,786 of the 1,850 formulas of 2021 to 2025) it runs no
  code; with the option 0 the build is the build before (100 of 100, 9 of 9, on the final build
  j231). With option 2 of the tight sets as well, it changes the search on 36 to 46 of 101 formulas
  checked, none run on the clock. The census of 2026-12-27 overstated its reach: it propagated the
  file's unit clauses before reading, which the pass does not. Rule: **a census that prepares the
  formula otherwise than the pass reads it (units propagated, clauses dropped) misstates the pass's
  reach: read the formula as the pass does**. Its run beside part B is in part B's bullet.
- **The cancellation pass: sums over cliques whose members imply one clause (bead
  `SAT-playground-d96.134`, part B, 2026-12-27/28; option `structcancel`, `src/structcancel.rs`, on by
  default since 2026-12-28, the owner's call)** — the second shape of the same request (solver README, "Cliques whose members imply one
  clause: the cancellation pass"; CONVENTIONS, "Cancellation of sums over cliques", binding). A clique G
  of literals that exclude each other pairwise, each member g of which implies the same clause R (a
  clause (¬g ∨ R)), gives the bound "at most as many members of G are true as literals of R" (ΣG ≤ ΣR).
  The pass reads such bounds from the input clauses alone, late in the stage (after the matching pass;
  it does nothing once a step before it has refuted the formula). A literal that stands more often on
  the right than on the left takes out every bound with it on the right, until no balance is negative;
  the bounds left add up so that every literal of positive balance is false, and a clause of the file
  all of whose literals have positive balance, or a variable with both literals positive, refutes the
  formula. The sum is written into the stage's VeriPB proof (each clique's at-most-one constraint, each
  bound, the sum), every bound checked again from the file first. Its limit is `structcancelticks`
  (20,000K). **It refutes `php12e12` and `php14e14` (2021) at 3 of 3 seeds in under 0.05 s with no
  conflict**, every proof through the gate; the default gives no answer in 1,800 s, and no solver of
  2021 answered them by 5,000 s. On the 1,850 formulas of 2021 to 2025 it keeps bounds on those two
  only and hands nothing elsewhere: to 2,000 conflicts on 782 formulas the search is the default's,
  with the work higher by the pass's own exactly (0.29% of those short runs' work; a median of 283K
  ticks where it completes, at most its limit). Built by a delegated agent on main before part A,
  merged on top of part A by the orchestrator (worktree branch `cancel134`, frozen build
  `solver/13-j242-cancelint-snapshot`) and checked with a fuzz test of its own (2,340 runs: planted
  systems of bounds, twelve kinds of damage, renamed copies, damaged copies of the targets, half with
  part A on; every refutation through the gate, no refutation of a formula with a model, 1,056 models
  checked; `log/cancel-2026-12-28/`); Codex clean in round 1; the suite 974 of 974, the smoke test 9
  of 9, and with both options 0 the build is the default before (100 of 100, 9 of 9). **The rule is
  sufficient, not complete**: an extra bound that is valid by itself can take the contradiction away
  (a clique's own pairs read the other way round put a literal on a right side). A choice by a linear
  program finds those on planted systems, but on the tracks the pass is limited by which bounds it
  reads, not by how it picks among them (bead `d96.134.1`, the census of 2026-12-29 at the end of this
  item). *Each alone and both together on the clock* (2026-12-28; README, "Parts A and B, each
  alone and together, on the clock"; `log/cancel-2026-12-28/`, `ab.sh`, `EXPECT.md` written before,
  `read_ab.py`): the 35 formulas where a part acts (the 5 targets, the 26 where part A hands units, the
  4 where its column clauses act), seeds 3 to 5, 1,800 s, six arms on the merged build j242. **Solved
  runs of 105: the default 90, part A 99 (either option), part B 96, both 105**; every one of the 54
  refutations of the targets with no conflict and no decision (`rphp` 11.0 to 27.6 s, `php` under 0.6
  s), no contradiction, all 594 answers confirmed. Part A with option 2, part B and both have the
  default's search on all 90 runs both answer (conflicts, decisions, propagations), and the work is
  higher by the steps' own exactly: part B's work line, and for part A the matching pass's extra work
  (49K to 91K ticks; the line's `lift_work` is larger because it also counts the round over the
  shortened formula that replaces the second round of the tight sets) plus 2 ticks a unit in the
  control split's reading, where the stage hands those units already. Option 1's column clauses move
  the search on the four (`sgen1` sooner at 3 of 3 seeds, `sgen3` at 2 of 3). The parts do not
  overlap: part B's targets have no tight set, and part B finds nothing on part A's. Rule: **to check
  that a step adds only its own work, compare the whole pass's work line of the two arms, not the
  step's own counter**, which can include work the other arm does under another name. **The owner's
  answers of 2026-12-28: "1. Yes default on", "2. Yes default on", "3. Default off"** (option 2 of the
  tight sets stays off). *The flip* (bead `d96.134.2`; README, "On by default since 2026-12-28"):
  `structmatchlift` 2 and `structcancel` 1 in `src/options.rs`; `--structmatchlift=0
  --structcancel=0` in every stock option list and in the helper solvers' lists. Under work limits,
  every exact field: the A/B run's build given both options against the new build with no option,
  100 of the 100 medium formulas identical; the new build given both zeros against the build before,
  100 of 100; the stock path 9 of 9; and the new build with no option reproduces all 105 rows of the
  A/B run's arm "both, option 2" (answer, conflicts, decisions, propagations, work, the passes' lines,
  both checks). A check of the wiring, not a new measurement; no track and not the 2026 holdout was
  run with it. Rule: **after a flip, read the default off the binary's `--help` and run one target
  with no option before freezing the build** (the first build of this flip had the comment changed
  and the value still 0).
  *The bounds chosen by a linear program, a census* (2026-12-29; bead `d96.134.1`, closed; solver
  README, "Choosing the cancellation pass's bounds by a linear program: a census"; measured, no
  solver code). A census build of the pass dumped every bound it reads on the 684 formulas of 2021
  to 2025 where it reads one (9,549,940 bounds; its line is the census of 2026-12-27's in all 16
  fields), and one LP per formula found the largest set of literals that any nonnegative weighting
  of the bounds forces false. **It refutes the same two formulas as the rule (`php12e12`,
  `php14e14`) and no other, and no formula the default leaves unsolved: nothing was built.** On 680
  of the 684 every bound has a right literal that stands on no left side, at once or after the
  bounds it depends on are removed, so every valid weighting gives it 0; on the planted systems of
  the fuzz test, whose right literals do stand on left sides, the LP refutes 34 of the 39 the rule
  misses. The LP relaxation of the bounds with every input clause (by Farkas' lemma, no solution
  exactly when a nonnegative sum of bounds and clauses gives 0 ≥ 1) has a solution, checked in
  floating point, on 158 of the 160 unsolved and 99 of the 101 hard formulas (four without a
  verdict), and refutes one easy formula beyond the rule. VeriPB and the gate accept 82 of 82
  proofs of the refutations found. The 31 formulas where the pass stopped at its limit before it
  read a bound keep no bound after the reduction either, read at 10 and 100 times the limit (one
  unsolved formula is still at the limit at 100 times, with no bound read). The
  owner's call: a census of the bounds the pass does not read (other cliques, at-most-one
  constraints written with auxiliary variables, right sides of several clauses); I recommended not
  now. Rules: **before building a better choice among the constraints a pass reads, apply the
  choice's necessary condition to them** (here, a right literal on no left side weighs 0: it
  emptied the choice on 680 of 684 formulas in seconds); **a census over the formulas where a pass
  reads something leaves out those where it stopped at its limit before it read anything: list
  them as well**.
  *The bounds the pass does not read, a census* (2026-12-29/30; bead `d96.134.3`; solver README,
  "Bounds the cancellation pass does not read: a census"; measured, no solver code). The owner said
  yes to it. A census build read four kinds on top of the pass's own bounds: exclusions by unit
  propagation (A), right sides by unit propagation (B), other cliques (C), and the implications its
  filter drops (D, with the clauses only). It ran on the 1,600 formulas of 2021 to 2025 within the
  stage's limit (a delegated agent, checked by me). **Added up with weight 1, the way the pass adds
  them, these bounds refute no hard or unsolved formula: nothing to build for the pass.** With
  weights from an LP, A, B and C together refute two hard reconfiguration formulas of 2022. With
  the input clauses in the sum (the LP relaxation), four unsolved formulas are refuted, every proof
  through the gate and each checked again with code of my own. `satch2ways17w`, `18u` and `18wu`
  (2021; no entrant answered them in 5,000 s) fall to the matching pass's own Hall set, over
  at-most-one constraints written through AND gates that only unit propagation sees. The step with
  implied exclusions reads those pairs (1.83 million on `18u`) but its covers cut across the holes
  (largest column 17, holes of 19), and columns as the largest cliques first find them.
  `openstacks-…-p30_3.025` (2024; seven entrants refuted it, the fastest in 2,285 s) falls to a sum
  of bounds of A, clauses and root units whose weights differ by up to 193 times. Its exact sum and
  its premises check, and the gate accepts the proof with 6 fresh literals in the median clause and
  rejects it with 7. The owner's call: a third cover in the step, as an option measured first where
  it finds nothing (recommended; the two covers match every row on 601 of the 1,146 formulas of
  2023 to 2025), and an LP pass (not now; noted on bead `d96.54`). Rules: **a census of the inputs
  a pass does not read asks both the pass's own rule and the relaxation with the input clauses;
  here only the second found anything**; **read a refuting sum before proposing a pass for it**
  (three of the four sums were an argument the solver already makes, with other columns); **pin
  the waiting parent of a pool too, not only its workers**.
  *The third cover: columns as the largest cliques* (2026-12-30; bead `d96.134.4`; solver README,
  the section of that name; option `structexclclique`, **on by default since 2026-12-30, the owner's
  call**, with a limit of its own, `structexclcliqueticks`, 100,000K). The owner's answers: "1. Yes but measure", "2. No" (no LP
  pass). In the step with implied exclusions, when the first cover's matching leaves no row out, a
  clique is grown from every row literal that is not failed (its partners taken by the partners
  they share with it), and the cliques make the columns, the largest first; of one size, the one
  whose literals have the fewest partners in all, then the one grown first. **It refutes
  `satch2ways17w`, `18u`, `18wu` and `19u` (2021; no entrant answered them in 5,000 s, the default
  none in 1,800 s) at 3 of 3 seeds in 3.9 to 5.1 s with no conflict**, every proof through the
  gate, and 37 of 40 renamed copies of them. It also refutes `huck.col.11`, `k2fix` (both refuted
  by default by the cutting-planes pass) and 14 `mchess`/`php` mixed formulas that the step
  refutes anyway. Where it finds nothing (1,041 of the 1,061 formulas of 2021 to 2025 where it
  runs) it hands nothing: under the shipped defaults to 2,000 conflicts it finds nothing on 972
  formulas, and the search is the default's on 968 of them with the work higher by its own
  exactly (the other four are refuted by the step's second cover in both arms); it costs 8.53G
  ticks in all, 0.020% of the default's
  tick PAR-2 sum on the five years, 6 ms a formula in the middle and 2.2 s at the most. The first
  build broke ties by grown order and refuted 12 of the 40 copies: a clique of 17 of a hole's 20
  literals and 3 literals with 569 to 591 partners tied with the hole and was grown first. In the
  three copies the final rule misses, the matching pass's choice of rows (the shortest first, of
  one length in the file's order) leaves out a row of the Hall set (bead `d96.134.5`). Codex: one
  finding in round 1 (a scan not paid before it skipped), none in rounds 2 and 3. **The owner's
  answer of 2026-12-30: "On by default"** (I had recommended it). *The flip* (bead `d96.134.6`;
  README, "On by default since 2026-12-30"): `structexclclique` 1 in `src/options.rs`;
  `--structexclclique=0` in every stock option list and in the helper solvers' lists; the step's
  test helper names the 0. With no option the new build reproduces all 72 rows of the clock run's
  arm with the option (answer, conflicts, work, the step's line; every refutation through the
  gate). Under work limits, every exact field: the build before given the option against the new
  build with no option, 100 of the 100 medium formulas identical; the new build given the 0
  against the build before, 100 of 100; the stock path 9 of 9. The suite: 993 passed, none failed (3 ignored); and a run
  of it that logs every run where the third cover runs: its matching leaves a row out only in its
  own tests (37 of 747 runs: 29 refutations, 8 cut at its own limit before the check), and takes
  every row in 665 runs of 28 other test files. A check of the wiring, not a new
  measurement; no track and not the 2026 holdout was run with it. Rules: **a rule that picks among equal choices is tested on renamed
  copies of its targets before it is believed** (the tie-break of the first build was the literals'
  numbers in effect); **when copies fail, dump the step's graph from a scratch build and replay the
  rule outside the solver** (the replay matched the solver on all 44 files and compared four tie
  rules in a minute); **a step that reads another pass's rows inherits that pass's dependence on
  the order of the clauses**.
- **Assumptions (epic `SAT-playground-bp3`, 2026-11-15, closed 2026-11-18)** —
  one solver can be asked again and again under temporary values ("assume
  these bits for now"), keeping what it learned (`src/assume.rs`; test mode
  `--inccnf=1`; plan `plan/assumptions-plan.md`; solver README,
  "Assumptions"). Merged into main on 2026-11-18; the branch's worktree is
  gone. With the split off the search is the old one on all 400 cells under
  work budgets, field for field, and as fast (paired 400-cell run: wall PAR-2
  1.002 against 1.001 for the same build twice; the 52 long cells, build
  against build on neighbouring cores: 0.9994 for the search alone, 0.9999
  with the proof written, noise 0.1%). Its first user is the control split
  of `d96.8`, now in two stages: every case is first a question to one case
  solver, and only a case left open gets a sub-solver of its own. **The split
  is on by default since 2026-11-18, the owner's call** (`ctlsplit=1`,
  `ctlsplitassume=1`; the stock path adds `--ctlsplit=0`). Measured on the
  400 cells at seeds 2 and 3: 687 solved against 681, the gain and-11, and-12
  and and-15 at both seeds; it fires on the four oisc cells only, and every
  other cell keeps its search and pays the reading (0.36% of the work). The
  new defaults are that measured run, cell for cell (solver README, "The
  default flip, checked"). **No proof of the split on a real oisc cell is
  verified**: 24 hours of drat-trim gave no verdict on any of the four, and
  the owner took the default with that known. So do not write "every answer
  checked" for a default run on those cells (bead `d96.8.9`: a check case by
  case; `d96.8.8`: shorter proofs). The 2026 holdout has not been looked at
  with the split on. Not built and parked: steps 3 and 4, the simplifying
  passes inside a question with assumptions and adding clauses between
  questions (bead `SAT-playground-980`). Where else assumptions could save
  work was looked at on 2026-11-18 (solver README, "Where else assumptions
  could save work"): one place, the divider pass's chain of sub-solvers.
  **Built the same day and on by default** (bead `SAT-playground-lhf`,
  `structdivassume=1`; 0 is the chain as it was, a fresh solver for every
  pair): the pass loads the circuit into one solver and asks its row pairs as
  questions, in the focused search mode. On the five 2025 cells it proves the
  same pairs, and on `div_miter_lec__2` the compared bit's own pair too, so
  that cell needs no search; the pass takes 0.43 to 0.70 of the work, that
  cell's run goes from 272 s to 84 s, and every proof passes the gate, 1.7
  to 5.0 times faster. Eight cells of 2022 agree (0.23 to 0.77). It is time
  on cells already solved: no cell gained or lost, and about half of the
  small cells' gain is the search mode, not the one solver (solver README,
  "The divider pass's pairs asked of one solver";
  `tools/div_chain_check.py` runs a cell through both chains). The 2026
  holdout was not looked at for it.
- **Numbers stored as sorted bits (epic `SAT-playground-d96.9`, 2026-11-18, closed 2026-11-21)** —
  Z3 writes an integer as sorted bits and a test on it as a count, and
  propagation then runs from the bits to the test and not back; the 20 Bel's
  Pyramid cells are written that way. Built: a catalog of Z3's encodings
  (`tools/z3_catalog.py`, venv `~/.cache/sat13-z3/venv`), a reader by meaning
  (`tools/number_read.py`), the reading as a structure pass
  (`src/structnum.rs`, `--structnum=1`, **off by default**; held to the reader
  clause for clause by `tools/number_pass_check.py`) and a census of 2025 and
  of 2020 to 2024 (`benchmarks/rl/numbers_2025.tsv`, `numbers_prior.tsv`). The
  pass reads all 20 pyramid cells (113,999 clauses; a placement then sets its
  label bits in 2,930 to 3,000 of 3,000 sampled cases, 359 to 1,362 before).
  With the shipped limits it costs 10.9G of work over the 2025 suite (0.14%
  of a run's tick PAR-2 sum) and leaves the search as it is on every cell
  where it writes nothing (368 cells compared field for field). **It does
  not make the search faster**: on the 27 cells of 2025 it changes, under a
  work budget and up to eight seeds, 127 solved runs against 132 without it
  (pyramid cells with a model 44 v 46 of 80; the refuted ones 0.963 of the
  work); on the 69 prior-year files it changes, 76 v 76. Two-seed runs
  before that had looked like a gain (31 v 28) and were luck. The pass covers
  that one primitive only. A second round (2026-11-19/20, beads `d96.9.8` to
  `d96.9.12`; solver README, "A reader that is blind to the encoding") made
  the reading general, as tools, and measured it. `tools/one-way` with
  `tools/oneway_census.py` counts from which sides propagation sees an
  implied clause, and finds hidden equal variables: set a variable on, then
  off; a literal that follows both times is equal to it. That blind step
  finds the pass's links on all 27 cells with no reading of numbers. It
  finds a hidden equal variable on 160 of the 381 cells measured of 2025
  and on 656 of 1,751 prior files (`benchmarks/rl/oneway_2025.tsv`,
  `oneway_prior.tsv`). `tools/enc_catalog.py` has 140 toys of the usual
  encodings (PySAT, venv `~/.cache/sat13-enc/venv`): most lose nothing;
  binary-coded numbers, adders and a clause a forbidden pair lose what no
  two-literal clause gives back. `tools/sum_read.py` reads sums written with
  adders: the face counts of the pyramid lose 91% of what a bound rules out.
  **In a search none of it paid**: the orders between labels as clauses (run
  7: 61 v 58 solved runs of 92, refuted cells 0.990 of the work), the face
  counts made to propagate (run 8: 37 v 39 of 48), the blind step on 24
  cells of other families (run 9: 63 v 64 of 76). The blind step also costs
  minutes where the pass costs seconds. **A rewritten file can blind a
  reader of the solver that goes by shape** (three sorter miters lost their
  sorter pass in run 9): before trusting a file-rewrite test, compare the
  structure stage's lines of both arms
  (`log/sorted-bits-2026-11-18/timing/stage_diff.py`). **Why none of it
  paid** (2026-11-20/21, bead `d96.9.13`; solver README, "Writing the
  encoding afresh"): the solver's own simplifier rewrites Z3's encoding by itself.
  `tools/live_set.py` rebuilds the clauses the solver holds at a moment of a
  run from a proof (the cell, plus what the proof adds, less what it
  deletes) and tests them. On the 20 pyramid cells with the pass off, a
  placement sets its label bit in 19% of the sampled cases in the file, in
  52% after the first simplification and in 99.6% after 30,000 conflicts
  (0.2% to 3.1% of a refuted cell's run); after 300,000 conflicts what the
  solver holds is of the same size and make-up with the pass or without
  (0.6% apart in variables), three quarters of it placements. Handed the rewritten cells from the start (run 10), it refutes
  the ten refuted ones in 1.011 of the work (four seeds) and finds a model
  on the other ten in 42 of 80 runs against 46. So a pass that writes the
  encoding afresh has nothing to do there. **Before a timing run for
  added clauses or a re-encoding, take a snapshot** (`live_set.py snap`,
  minutes): it shows whether the solver comes to hold the clauses by
  itself. **The owner decided on
  2026-11-21: the number pass stays off, and everything stays as tools**
  (bead `d96.9.7`; the epic is closed). Not asked and not measured: whether
  stronger reasoning over the face counts (cutting planes) would shorten a
  refutation (noted in bead `dqk`). Solver README,
  "Numbers stored as sorted bits". The pass's rules are in `CONVENTIONS.md`
  ("The number pass"): after a change to what a reader takes, every target
  cell and the 400-cell census come before any timing run; and a new pass
  with work of its own goes behind the XOR reading and is checked with the
  same-search run (`log/sorted-bits-2026-11-18/same-search/`).
- **`plan/rl-scheduler-solver13-plan.md`** — the RL scheduler. Replace
  kissat's *timing* layer (when to probe / eliminate / reduce / rephase /
  reorder / switch mode, how hard to restart, later per-pass effort) with a
  small CPU MLP consulted every X search ticks. Every mechanism stays
  byte-identical; train offline from logged and fork-branched trajectories
  first. §10 is the work order, §8 the evaluation discipline, §11-15 the
  decision log and review passes. Read it before touching the policy
  modules (step A, 2026-09-16/17): `src/policy.rs` (tick limit, epoch
  clock, stage-1 chokepoints, random modes, counter audit),
  `src/policy_log.rs` (raw-state logger), `src/policy_static.rs` (static
  features), `src/policy_obs.rs` (the observation vector),
  `src/policy_net.rs` (weights file, forward pass, margin) and
  `src/policy_fork.rs` (fork mode). The solver README has the environment
  table, recipes and what each step measured. Step B (2026-09-18) added
  the data tooling at the repo root, `tools/rl_collect.py` (the
  collector: one pass = one job table, frozen binary, process groups,
  model checks, resume), `tools/rl_dataset.py` (logs to parquet),
  `tools/rl_features.py`, `tools/rl_split.py`, `tools/rl_cells.py`,
  `tools/rl_fit_work.py`, `tools/rl_normalize.py`, `tools/rl_xd_sweep.py`,
  and the committed tables under `benchmarks/rl/` (families, split,
  cells with `B_cell`, static features, the work-clock fit, the
  normalization). The offline tools run in the venv of
  `tools/rl/requirements.txt`. The stock traces live in
  `log/rl-stock2025-2026-09-17-23-00-35`, `log/rl-stock2026-2026-09-18-02-04-37`
  (evaluation only) and `log/rl-band2025-2026-09-18-06-20-44`; every
  fitting script reads only the 2025 training split.

## Build, run, test

```bash
cd solver/13-kissat-rs && bash build.sh          # builds target/release/sat-solver
bash run.sh path/to/instance.cnf /tmp/outdir     # competition interface
cargo test
bash tools/smoke_test.sh solver/13-kissat-rs     # run after EVERY solver change
```

Solver 13's `build.sh` is deliberately **generic x86-64** — measured
2026-09-05, `-C target-cpu=native` (AVX-512 codegen) is 8-11% *slower* on
search-bound cells, and the reference kissat is itself generic `-O3`. Do not
re-add `target-cpu=native` here. The release profile sets `strip = true`, so
profiling needs `CARGO_PROFILE_RELEASE_STRIP=false
CARGO_PROFILE_RELEASE_DEBUG=1 cargo build --release`.

One build switch is known and left off on purpose: the jump switch,
`-C llvm-args=-x86-branches-within-32B-boundaries`, which pads jumps away
from 32-byte boundaries. On this host's processor (Xeon Gold 6154) the same
search then runs in 0.980 of the summed time on the 400 cells and 0.962 on
the typical cell, with the same cells solved (2026-11-17). The owner left it
off on 2026-11-18 (bead `SAT-playground-b1w`, closed): it helps only Intel's
processors of 2015 to about 2020, and the C kissat would have to be built the
same way for time comparisons to stay fair (not measured). It is useful when
two builds have to be compared, because it takes most of the placement luck
out (solver README, "A finding on the side: the jump switch").

`tools/current_solver.sh` resolves "the current solver" to the
highest-numbered `solver/NN-*` with `build.sh` + `run.sh`, so the harness
targets solver 13 by default; override with `SAT_TARGET_SOLVER`.

## Solver interface contract

Every iteration provides `build.sh` (no args) and `run.sh <cnf> <out_dir>`.
`run.sh` prints exactly one `s` line — `s SATISFIABLE` (plus `v` lines of
space-separated literals terminated by `0`, ≤4096 chars per line),
`s UNSATISFIABLE` (plus a proof at `<out_dir>/proof.out`: for solver 13 one VeriPB proof,
which its `run.sh` asks for with `--veripb=1` since 2026-12-30; a DRAT proof for the earlier
iterations and with `--veripb=0` in `SAT_EXTRA_ARGS`), or
`s UNKNOWN`. `c` comments allowed anywhere; partial SAT assignments are fine
if every original clause is satisfied.

## Evaluation

The decision metric, in order:

1. **Solved instances.**
2. **Tick PAR-2** — the same PAR-2 sum, but counted in work units instead
   of seconds: a solved cell costs the work it used, an unsolved cell costs
   twice the work budget it was given. A work unit is the plan's work clock
   **W = `statistics.ticks` + k_res × `eliminate_resolutions`** (plan §3.4).
   Use W, **not `search_ticks`**: search ticks leave out probing and
   elimination, which are exactly the passes the scheduler is allowed to
   move, so a policy could look cheap just by pushing work out of search.
   W is deterministic, so the solved part of this number comes out the
   same on a loaded host and an idle one.
3. **Wall PAR-2** — the competition metric, reported alongside.

W is in the harness output since plan step A′ (2026-09-15). Solver 13
prints one `c workclock ...` line at every exit, including the SIGTERM
from `timeout`, with `ticks`, `eliminate_resolutions`, every other work
kind, `k_res` and `work` (= W). `feature_ablation.py`'s results TSV
carries `ticks`, `eliminate_resolutions` and `work` per cell and its
verdict prints tick PAR-2 next to wall PAR-2; `run_kissat_full.sh`'s
`results.csv` carries the same plus `search_ticks` and `probing_ticks`,
and `compare_full_runs.py` prints tick PAR-2 for solver-13 pairs. The C
kissat never prints `statistics.ticks`, so its arm records NA, never 0,
and so does any cell whose solver printed no line. A solved cell costs its
W; an unsolved cell costs twice the W it reached before the kill, so under
a wall limit only the solved part of tick PAR-2 is load-independent (the
reports print the unsolved part separately). `SAT_LIMIT_TICKS` (plan step
A), which limits W, makes the whole number deterministic. `k_res` is a
provisional constant in `solver/13-kissat-rs/src/statistics.rs` (details
in the solver README, "Work clock"), refit from the stock traces in step B.

**Splits** (plan §8). `benchmarks/sat-comp-2025-medium` (100 cells) and the
full `benchmarks/sat-comp-2025` (400) are training / in-distribution. Hold a
family-stratified validation split out of all fitting and select checkpoints
on it. `benchmarks/sat-comp-2026` is the true holdout, consulted **at most
once per promoted candidate** so it never becomes a second training set.
Solver 12's 296 v 292 on 2025 and 160 v 197 on 2026, long read as over-fitting,
were against August kissat runs that had solvers sharing cores (the pinning bug
fixed 2026-09-04); run fairly kissat solves 312-313 and 204, so solver 12 trailed on
both (solver README, "The 2026 holdout, second look"). Second look, 2026-11-12/13,
the default set with the walk: **249 v kissat's 204**, our stock 203.

Every RL comparison carries three arms: stock (policy off), policy-on with
`act == STOCK` (isolates logging and inference overhead), and the candidate.
Report per-family. ±2 solved is deal noise on 100 cells, so the decision
evidence is the 400-cell run plus the tick-deterministic comparison, not a
single medium-suite delta. A candidate that moves every cell's search
also needs a second seed (pass `--seed=1` in the arm's `SAT_EXTRA_ARGS`; the
later option wins): on the 400 cells the same stock binary under seeds 0
and 1 solves 311 v 312 but differs on 31 cells, 27 of them satisfiable
(2026-10-14), so a net gain of about 6 cells on one seed can be luck alone
(the local-search share: +11 on seed 0, −1 on seed 1).

Runs:

```bash
# A/B or N-way, simultaneous start on shared pinned cores (no host drift)
python3 tools/feature_ablation.py --arm 'cand:...' --arm 'base:' \
  --suite sat-comp-2025-medium --seeds 1 --jobs 32 --mem-mb 16000

# 400-cell paired run against kissat: two arms, disjoint pinned cores
# (-k picks the binary, -n names log/<name>-<timestamp>, -c is the core offset)
bash tools/run_kissat_full.sh -n kissat-<tag>   -j 16 -c 0  -t 3600 -m 16000 &
bash tools/run_kissat_full.sh -n solver13-<tag> -j 16 -c 18 -t 3600 -m 16000 \
  -k solver/13-kissat-rs/target/release/sat-solver &
python3 tools/compare_full_runs.py <kissat_log_dir> <solver13_log_dir>
```

Solver 13 has **no `SAT_*` feature toggles** — it is a kissat CLI port and
every knob is a kissat option. `feature_ablation.py` calls the solver-13
binary directly (`--seed=N`, the arm's `SAT_EXTRA_ARGS` split into kissat
options, then the CNF and the proof file), so
`--arm 'x:SAT_EXTRA_ARGS=--eliminateint=1000'` works; the matching
one-line passthrough in `run.sh` for the competition wrapper is plan §7
step 5b / §10 step 0.

## Correctness is absolute

Wrong SAT/UNSAT status, an invalid SAT model, a missing or invalid UNSAT
proof, or a premature non-budget `UNKNOWN` fails the gate always, no trade,
and must be debugged before tuning continues. Honest timeouts and
budget-consuming `UNKNOWN`s are priced into the metric and are not bugs.

**Our gate is not the competition's check (2026-12-30; bead `SAT-playground-m6x`; solver README,
"Proofs as the SAT Competition reads them").** The SAT Competition checks a refutation with the one
checker the team registers (dpr-trim, GRAT or VeriPB). That checker reads the input and `proof.out`
alone, and a proof it rejects disqualifies the solver. Where a step of ours derives a clause, our
proof is three files: `proof.out` is DRAT for the input plus the derived clauses, `proof.out.pbp` is
the VeriPB proof of those clauses, and `proof.out.derived.cnf` holds them. `tools/proof_gate.py`
checks VeriPB first, then drat-trim on `proof.out` against the input plus those clauses; when a
step refuted the formula, VeriPB's verdict alone decides. In a sample of 60 refutations by the
default solved in 100 s or less, drat-trim on the input with `proof.out` alone rejected 24 (23 of
the 24 with clauses derived before the first conflict), and writing those clauses in front of
`proof.out` repaired none. If the slower refutations behave the same, about 540 of the default's
865 refutations of 2021 to 2025 would be rejected. Models are valid, and so are refutations whose
proof uses no clause a step of ours derived. Never call a default run's refutations "valid as the
competition checks them". **The owner chose one VeriPB proof in `proof.out` (route (a), 2026-12-30):
`--veripb=1`, `src/proofmerge.rs` (README, "One VeriPB proof in proof.out"; CONVENTIONS, "One
VeriPB proof"). Route B, the owner's of 2026-12-30: the binary's default stays 0, and `run.sh`, the
competition interface, passes `--veripb=1`; the smoke test and `tools/bench.sh` send such a proof to
`tools/proof_gate.py`. Tools that run the binary itself (`feature_ablation.py`, `as_baseline.py`,
`parity.py`) write the DRAT proof unless they give the option.** On the default's 503 refutations in 100 s
or less, VeriPB and CakePB run as the competition runs them rejected none, accepted 478, and gave no
verdict on 25: 21 ran out of CakePB's default heap of 4 GB (all 16 formulas of the sample with 10
million clauses or more did, one of them with a proof of 12 KB) and 4 were not finished in 7,200 s.
The search is the same. The check takes about 7 times today's where the search refuted the formula,
because VeriPB checks and elaborates every lemma forward (16.2 GB of kernel proof for a proof of 3.6
MB on `gm24sparrc`). Among the stage's proofs, summed over the sample, the symmetry pass's take 6
times today's check and the parity pass's 23 times; the others about the same. With the option, say
which check finished; a refutation without a verdict is not "valid as the competition checks it"
either.

## Benchmarking operations

**Resource cap: at most 32 concurrent solver processes and 16 GB per
process.** The host has 36 physical cores (72 threads) and 502 GB RAM; the
4-core and RAM headroom keeps the machine usable and keeps marginal-cell
timing honest. `--jobs 32 --mem-mb 16000` for `feature_ablation.py`, `-j`/`-m`
for the `run_kissat_*` scripts; the memory number is a per-process ulimit, not
a reservation. Two paired arms split the budget (16 + 16 on disjoint pinned
physical cores), never 32 each.

**A run that dies on memory under the 16 GB limit is run once more with 30
GB** (the owner's decision of 2026-11-27; since 2026-11-28):
`tools/feature_ablation.py --mem-retry-mb` (30000 by default with `--arm`, 0
turns it off; at most `--mem-retry-jobs`, 4, at a time) and
`tools/run_kissat_full.sh -M/-R` for the runs against kissat. The cell's row
is the second run's; the first run is in `retries.tsv` (`retries.csv`), and
`tools/as_report.py` and `tools/compare_full_runs.py` list those cells. On
2025 this is `17.normalised` alone (solved on the second try in 219 to 251 s
in the run of 2026-11-29); `pj2002_k500` no longer dies under 16 GB.
**Solved counts from before 2026-11-28 have no second try**: compare runs of
before and after on the cells that needed none.

- Check for live solver/bench processes before launching anything parallel,
  and ask if a sweep is already running.
- **Marginal-cell timing is invalid while another 32-way sweep runs.** Under
  contention a SOLVE is trustworthy but a TIMEOUT is not. Schedule margin and
  wall measurements on a quiet host.
- **Two builds of the same search are not equal in speed.** A rebuild puts
  the code and the solver's fields at other addresses, and on this host's
  processor that alone moves the wall mean of the 20 timing cells by about
  0.7% and one cell by up to 3%, either way (2026-11-16: main with one unused
  option added is 0.9933 of main). One binary against itself gives 1.0007, so
  that is not the measure for two builds. Before hunting a slowdown under 1%,
  compare instruction counts: `tools/as_counters.py` (solver README,
  "Assumptions", "Speed").
- **The harness keeps each job's answer checkers on the job's own core since
  2026-11-18** (bead `SAT-playground-209`). Before that,
  `tools/feature_ablation.py` pinned each solver to a core, but the model
  check, drat-trim and VeriPB ran wherever the kernel put them, and some
  landed on the second hardware thread of another job's solver core. That
  solver ran at about 60% speed meanwhile; the same build twice differed by
  -38% to +75% in clock ticks on a cell. **Every 400-cell wall number of this
  harness from before 2026-11-16 carries that noise**; solved counts and work
  numbers do not, and the paired run of 2026-11-16 used a wrapper with the
  same fix. `python3 tools/feature_ablation.py --selftest` checks the pinning
  in a few seconds.
- **A 400-cell run resolves about half a percent of summed time, not less.**
  On the long cells that wait on memory, two runs of one build differ by 0.7%
  typically, by more than 3% on one cell in five and by up to 15%, with the
  core and the neighbours a run gets (2026-11-17, the same build twice in one
  harness run). Put the baseline build in a second time as an arm, so the run
  shows its own floor, and read the tables of `tools/as_report.py`. For a
  smaller difference, run a cell's two builds at the same moment on two
  neighbouring cores of one socket and swap them: `tools/as_pairtime.py
  --suite DIR --conflicts 0 --pairs ... --proof file` gave 0.9999 with a noise
  of 0.1% on 52 long cells, where the harness run had shown 1.011.
- Long sweeps run for hours and `--seedgate` writes `results.tsv` only at the
  end — launch detached, record the run directory and PID, read progress from
  `_work/<idx>` scratch dirs.
- **A job started from an agent session dies when that session is closed.**
  Seen with T3 Code: each session is a systemd scope, and closing it stops
  every process in it; `nohup` and `setsid` do not help. On 2026-11-15 this
  ended five 24 h proof checks 12 hours in. Start anything that must outlive
  the session with `systemd-run --user --unit=<name> --collect <command>`,
  and record the unit name (`systemctl --user status <name>` shows it,
  `systemctl --user stop <name>` ends it). For a unit that runs many
  processes add `-p OOMPolicy=continue`: systemd's default stops the whole
  unit when the kernel ends one of its processes for memory.
- Killing a run means killing the wrappers *and* the solver children:
  `pkill -f 'bench_reference'; pkill -f 'kissat.*\.cnf'`, then verify with
  `ps`.
- Reference-solver runs go through `tools/run_bench_reference.sh`; pinned
  versions and baseline provenance are in `benchmarks/REFERENCE_SOLVERS.md`.

Calibration: the SAT Competition main track runs 5000 s / 30 GB / 8 cores.
In 2024 kissat-sc2024 won at PAR-2 2788 and 306/400 (the published table);
in 2025 AE-Kissat-MAB won at PAR-2 2265 and 327/400, Kissat-public second
with 321 (the competition's slides). PAR-2 = runtime for solved
instances plus twice the timeout for each unsolved one, lower better.

## Conventions

- Rust; binary name `sat-solver`; no external SAT/SMT solver dependencies.
- Each iteration is self-contained — copy-and-modify, never a workspace
  dependency between iterations.
- Red-green TDD for behavior changes where practical. Test small hand-crafted
  CNFs before competition-sized ones.
- Never modify `tools/smoke_test.sh` unless explicitly asked.
- Record improvements *and* important rejected attempts in the solver README
  with log paths, machine metadata, and measured impact, so future loops do
  not repeat them.
- Treat stale "rejected for default" notes as hypotheses to re-measure, not
  settled verdicts.
- When reporting command-derived status, show the command and its relevant
  output in the reply; do not rely on hidden tool output.
- Agents share the main checkout on `main`: check `git status --short` and
  live processes before editing, and stop and ask if another agent is in the
  file you need. Coordination details: `plan/agent-coordination.md`.
- For background subagent tasks in Discord, set the task notify policy to
  `silent`; when reporting manually there, mention bjlkeng as
  `<@817490773179760662>`.
- The static benchmark site under `docs/` deploys to
  `https://bjlkeng.io/SAT-playground/`; conventions in `docs/SITE_WORKFLOW.md`.
  Use the `debug-web-visualizations` skill for anything visual.

## Session completion

This repo is **team-maintainer** in the Beads sense: closing beads, running
the gates, committing, and pushing are part of session close, and the Beads
block's conservative default does not apply here.

1. File beads for remaining work; close what is finished.
2. Run the gates for whatever changed (`bash tools/smoke_test.sh
   solver/13-kissat-rs`, `cargo test`).
3. Run the Codex review loop below until it is clean.
4. Nothing to do for beads: the `pre-commit` git hook exports the tracker
   to `.beads/issues.jsonl` and stages it on every commit. Auto-export alone
   is not enough — it is throttled to once a minute, so between exports the
   file lags the database (measured 2026-09-15: database 5 issues, file 2).
   bd also reads that file back in, so a stale export silently restores
   issues you deleted (measured 2026-09-14: 309 deleted issues came
   straight back). There is no Dolt remote; the tracker syncs through git.
   `bd remember` memories are **not** exported at all — if a lesson matters,
   write it into `plan/` or a solver README, which is where this project's
   durable knowledge lives.
5. `git pull --rebase && git push && git status`.

Work is not done until `git push` succeeds. Never stop at "ready to push when
you are".

## Code review

**No manual PR review happens here.** Every change is reviewed by Codex on
GPT-6-Astra at maximum reasoning effort, and Claude applies the fixes:

```bash
codex review --uncommitted -c model="gpt-6-astra" -c model_reasoning_effort="max"
# or, against a base branch / a commit:
codex review --base main   -c model="gpt-6-astra" -c model_reasoning_effort="max"
codex review --commit <sha> -c model="gpt-6-astra" -c model_reasoning_effort="max"
```

Loop: review → Claude fixes the findings → re-review, until a pass returns no
significant findings. What counts as significant, in priority order:

1. **Correctness** — anything that could produce a wrong SAT/UNSAT answer, an
   invalid model or proof, UB, a data race, or a panic on a valid instance.
2. **Metric impact** — anything that could move solved count, tick PAR-2, or
   wall PAR-2 the wrong way, including accidental trajectory changes in
   code that is supposed to be behavior-neutral.
3. Everything else (style, naming, taste) is optional; do not spend loop
   iterations on it.

Record the review verdict in the bead for the work and in the commit message
when the review changed the patch.


<!-- BEGIN BEADS INTEGRATION v:1 profile:minimal hash:6cd5cc61 -->
## Beads Issue Tracker

This project uses **bd (beads)** for issue tracking. Run `bd prime` to see full workflow context and commands.

### Quick Reference

```bash
bd ready              # Find available work
bd show <id>          # View issue details
bd update <id> --claim  # Claim work
bd close <id>         # Complete work
```

### Rules

- Use `bd` for ALL task tracking — do NOT use TodoWrite, TaskCreate, or markdown TODO lists
- Run `bd prime` for detailed command reference and session close protocol
- Use `bd remember` for persistent knowledge — do NOT use MEMORY.md files

**Architecture in one line:** issues live in a local Dolt DB; sync uses `refs/dolt/data` on your git remote; `.beads/issues.jsonl` is a passive export. See https://github.com/gastownhall/beads/blob/main/docs/SYNC_CONCEPTS.md for details and anti-patterns.

Profile for this repo: **team-maintainer** — see "Session completion"
above, which overrides the Beads block's conservative git default.

The bd git hooks are installed (`bd hooks install --beads`; scripts live in
`.beads/hooks` and `core.hooksPath` points there). `pre-commit` exports the
tracker and stages it, `post-merge` and `post-checkout` import it back. If
you pull this repo into an older checkout and bd reports `workspace identity
mismatch`, that local database predates the 2026-09-15 re-init: delete
`.beads/embeddeddolt` and let bd rebuild it from `.beads/issues.jsonl`.

Note that `bd setup claude` and `bd init` rewrite this block and
`.codex/hooks.json`. After running either, re-check this section and the
Codex `SessionStart` matcher (it must include `compact`).
<!-- END BEADS INTEGRATION -->
