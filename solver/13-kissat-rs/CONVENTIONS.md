# solver 13 port conventions (BINDING for every module)

Reference: `benchmarks/reference-solvers/kissat-latest/src` (kissat 4.0.4,
built `gcc -O3 -DNDEBUG`, i.e. NDEBUG defined; LOGGING/METRICS/COVERAGE/
CHECKING/EMBEDDED/QUIET/NOPTIONS/NPROOFS **not** defined). Port exactly what
that build compiles: skip `#ifndef NDEBUG`-only and LOGGING/METRICS-only code;
KEEP code under `!defined(NPROOFS)` (proofs are in) and `#ifndef QUIET`
(profiles/reports are in). `LOG`/`LOGCLS`/`assert` → omit (or debug_assert).

## Goal

Faithful transliteration: same algorithms, same data layouts where they affect
trajectory (watch order, clause order, sort tie-breaks, PRNG, tick counting),
same option names/defaults, same statistics. Oracle: identical `-s` statistics
vs the reference binary at fixed `--conflicts=N` limits.

## Naming / layout

- One Rust module per C file, same stem: `analyze.c` → `src/analyze.rs`.
- Functions: drop the `kissat_` prefix, keep the rest verbatim:
  `kissat_sort_deduced` → `pub fn sort_deduced(...)` in its module.
  Static (file-local) C functions keep their names as private fns.
- All solver state lives in `pub struct Solver` (in `internal.rs`), fields
  named exactly as in `struct kissat` (C `import` field → `import_`, C
  `clause` field → `clause`, etc.; rename only Rust keywords with trailing
  underscore: `export` → `export_`, `struct` → n/a, `mode.last` fine).
- Functions take `solver: &mut Solver` as first arg (free functions, module-
  qualified), mirroring C call sites: `analyze::analyze(solver, conflict_ref)`.

## Types

- C `unsigned` → `u32`; `int` → `i32`; `uint64_t`/`size_t` counters → `u64`
  (use `usize` only for actual indexing); `double` → `f64`; `bool` → `bool`.
- `INVALID_LIT`/`INVALID_IDX`/`INVALID_REF` → `u32::MAX` (`INVALID` const).
  `INVALID_LEVEL = u32::MAX`, `MAX_ARENA` etc. per arena.h/reference.h.
- Literals: `lit = 2*idx + negated`, `NOT(lit) = lit ^ 1`, `IDX(lit) = lit>>1`,
  `SGN(lit) = lit & 1` — see literal.h. Externals are `i32`.
- `STACK(T)` → `Vec<T>`. kissat stack ops map: `PUSH_STACK`→`push`,
  `POP_STACK`→`pop().unwrap()`, `PEEK_STACK`→`v[i]`, `TOP_STACK`→`*v.last()`,
  `CLEAR_STACK`→`clear`, `SIZE_STACK`→`len`, `RESIZE_STACK(s,n)`→`truncate`.
  Do NOT replicate the C growth policy — capacity never affects semantics.
- `value` = `i8` (-1,0,1). `mark` = `i8`. `flags` bitfields → plain `bool`
  fields in a `Flags` struct (matches flags.h semantics).
- References into the arena: `type Reference = u32`.
- Watch words: vectors hold `u32` words exactly as kissat (`vector.h`); a
  watch is 1 word (binary: tagged lit) or 2 words (blocking-lit word + ref).
  Port `watch.h` unions as helper fns over u32 words — bit layout identical.

## Structural rules

- Keep C control flow recognizable: same loop structure, same early exits,
  same order of operations. Where C uses `goto`, restructure minimally
  (labeled break / small helper) without changing order of effects.
- Pointer iteration → index iteration. Where C caches `end` pointers and the
  container can move (arena during GC), mirror kissat's re-derivation points.
- Aliasing (e.g. propsearch mutates values while walking a watch list): use
  raw-slice unsafe or index juggling, but effects must occur in C order.
- Sorting: port `sort.c`/`rank.h` (radix sort with identical passes and
  stability) — never call std sort where kissat radix-sorts; tie-break order
  feeds schedules and hence trajectory.
- PRNG (`random.h`): port bit-exactly, same seeding, same call sites.
- Ticks: port `kissat_cache_lines` (utilities) exactly; increment ticks at
  exactly kissat's call sites. Ticks drive mode switching and effort limits.
- Statistics: `INC(name)`/`ADD(name,n)` → `solver.statistics.name += 1/n`.
  METRICS-only counters may be omitted (they are `#ifdef METRICS`).
- Options: `GET_OPTION(name)` → `solver.options.name` (i32). `GET1K` etc per
  options.h. Exact defaults/min/max from options.h OPTIONS table.
- Proof hooks: every `ADD_/DELETE_..._TO_PROOF`/`kissat_add_*`/`kissat_delete_*`
  proof call site must be preserved (proof.rs may stub early, but call sites
  stay so DRAT stays valid when enabled).
- `#ifndef QUIET` report/verbose code: keep (report.c prints drive nothing,
  but `-s` stats and `-v` reports are the parity oracle; profiles keep time
  accounting out of the search path).
- NO behavioral "improvements". If kissat has a quirk, port the quirk. Mark
  genuinely impossible-in-Rust spots with `// PORT NOTE:` comments.
- One deliberate difference in the output path (2026-12-23, bead
  `SAT-playground-d96.106`): **the end of the proof file.** kissat ignores what
  its last `fflush` and `fclose` on the proof file return, so a run whose last
  bytes of proof could not be written prints `s UNSATISFIABLE` beside a file
  that was cut short. Here `file::flush` and `file::close_file` return whether
  they succeeded (for a compressed proof: the compressor's exit status),
  `proof::release_proof` writes the last piece of the proof and hands on
  whether that write and the last flush succeeded (in kissat a last piece that
  cannot be written is fatal; here the run is over and the answer known), and
  `application::close_proof` returns both. A run that found a refutation then
  prints an error and no answer (exit code 1); a run with a model or with no
  answer says so in a comment line and goes on, since a model needs no proof.
  A piece that cannot be written in the middle of a run is fatal, as in
  kissat, and so is a flush in the middle of a run that fails (`flushproof`,
  the bytes an answer of the incremental mode is checked against). A new
  caller of `close_proof` that is about to print an answer has to read its
  result. The search is untouched. After any change to `src/file.rs`,
  `src/proof.rs` or the end of `application::run_application`:
  `cargo test --test proofend` (every byte limit below the proof's size on a
  small formula, a large proof, a proof of two pieces, a compressed proof, a
  model, and the shipped options under limits that cut each of the stage's
  files in turn).
- Hash maps (2026-12-31, bead `SAT-playground-d96.123.12`): **every hash map
  and set of the solver is a `crate::fixedhash::HashMap` or `HashSet`**, the
  standard types with the standard hasher's fixed keys, made with `default()`
  or `with_capacity_and_hasher(n, Default::default())`; a map with a hasher
  of its own names it (`structdouble`'s `Map`). The standard random keys make
  the order in which a map is visited differ from run to run, and where that
  order reaches a work charge, a choice or a stop at a limit, two runs of one
  build differ (the double-counting pass's work, bead d96.123.11; a loop of
  the arithmetic pass that tests its limit only after a key it has not seen).
  `fixedhash::tests::the_solver_draws_no_random_hash_keys` fails on a standard
  map with random keys anywhere in `src/`. The fixed order still depends on
  the keys: code whose result must not depend on the numbering sorts what it
  visits.

## What NOT to port

- allocate.c (malloc wrappers) — use Vec. error.c → panic/eprintln helpers.
- attribute/cover/keatures/kommon headers — compiler glue.
- main.c/application.c/handle.c get a thin Rust equivalent in main.rs
  (kissat CLI: options, `<cnf> [proof]`, exit 10/20/0, signal alarm handling
  minimal). witness printing per witness.c with 4096-char v-lines.
- dump.c (debug), testing harness files.

## Process

- Modules land non-compiling while siblings are missing; integration and
  `mod` wiring happen in `main.rs`/`lib` pass by the integrator. Do not
  reorganize other modules to make yours compile.
- Every ported module starts with a header comment:
  `// Port of src/<file>.c (kissat 4.0.4).` plus any PORT NOTEs.

## RL scheduler code (`src/policy.rs`; plan step A) — BINDING

The scheduler (plan/rl-scheduler-solver13-plan.md) moves kissat's *timing*
decisions; the mechanisms stay a faithful port. Rules for any edit that
touches the policy or a counter it logs:

- **Off means off.** With `SAT_POLICY` unset nothing of the policy runs on
  the search path beyond the `if solver.policy.on` test at each chokepoint.
  Never add policy work outside that branch.
- **Chokepoints are two-line branches.** A fire predicate reads
  `if solver.policy.on { policy::effective_limit(..) } else { limits.X }`
  and keeps kissat's own comparison operator and every other condition.
  The stock limit math (`INIT_CONFLICT_LIMIT`, `UPDATE_CONFLICT_LIMIT`,
  `update_mode_limit`, `SET_EFFORT_LIMIT`) is never edited; the policy only
  records the delta those macros compute.
- **STOCK must be exact.** With the policy on and the stock action every
  predicate equals the stock value; `last_fire + 1 × stock_delta ==
  limits[T]` after every fire. `tools/parity.py --solver-env SAT_POLICY=stock`
  (20/20 at 100 k conflicts) is the oracle; run it after every chokepoint
  change together with the plain parity run.
- **`observe()` and `log_row()` are pure.** No draw from `solver.random`,
  no allocation the arena or watch layout can see, no increment of a
  counter a heuristic reads. The policy's generator is `policy.rng`, never
  `solver.random`.
- **New counters stay out of the `-s` block.** `parity.py` compares every
  printed counter and `--phases` every `c [name]` line against the C. A
  re-enabled METRIC counter is a never-printed field; the `GET` message
  sites of METRIC counters keep printing `u64::MAX` as the reference build
  does. Counters are declared once, in `statistics_fields!`.
- **`K_RES` lives in `src/statistics.rs` only.** The harness reads it back
  from the `c workclock` line; nothing else hard-codes it.
- **Static features and hooks are pure too** (`src/policy_static.rs`,
  `src/policy_obs.rs`). The one-pass feature computation reads the arena
  and watch lists and writes only `solver.policy`; its BFS sample draws
  from its own generator. A hook inside a pass (lucky, warmup, backbone,
  sweep, substitute) is a two-line `if solver.policy.on` branch that
  records a value into `policy.notes` and nothing else.
- **Fork mode never touches the parent's files from the child**
  (`src/policy_fork.rs`). Flush stdout, stderr and the log before every
  `fork()`; in the child redirect the streams first, forget the parent's
  log handle (its file offset is shared), open the child's own log with
  the same alias rules, and `_exit` on any failure. Fork mode is refused
  at start with a proof or `-o` file, and the signal handler only ever
  `kill`s children, never waits or prints.
- **Regimes belong to a fork child only** (`policy::regime_start`, the regime
  points of `src/policy_fork.rs`; plan §11, 2026-10-03). A regime child may
  set the four options `target`, `restartint`, `restartmargin` and
  `reluctantint`, hold or hand over the mode switch through
  `effective_limit` (the switch itself stays kissat's `switch_search_mode`,
  `mode.rs` is not edited), re-initialise the reluctant sequence, and, for
  `reroll`, re-seed `solver.random` once. Nothing else: no new mechanism,
  and no path to `regime_start` from a parent, a random mode or the net.
  With no regime in force `effective_limit` and `record_limit` behave as
  before; both parity runs are the check after any edit here.
- **A weights file must match this binary's observation layout.** The
  file carries the input count and the FNV-1a hash of
  `policy_obs::names()`; changing, adding or reordering an observation
  entry changes the hash and every existing weights file is refused, on
  purpose. Regenerate fixtures with `tools/rl/policy_net.py --fixture`.
- Mark every line that is not in kissat with a `// Not in kissat` (or
  `METRIC, re-enabled`) comment, so a port audit can still tell the C from
  the additions.

## The structure pass (`src/structure.rs`, `src/structproof.rs`, `src/structsym.rs`, `src/structparity.rs`, `src/structcount.rs`) — BINDING

Not in kissat. Off means off: with every `struct*` option at 0 the parser
hands literals to `internal::add` as before and no code of the pass
runs, so `tools/parity.py` stays exact. Since 2026-10-10 `structsym` and
`structparity` are on by default (promoted after the 2025 runs and the
single 2026 holdout), since 2026-10-13 `structcount` too, and since
2026-10-18 the parity engine `gauss` (`src/gauss.rs`, README "The
parity engine"), since 2026-10-20 `structarith`, since 2026-10-27
`structsort`, since 2026-10-28 `structdiv`, since 2026-10-31 `structdd`,
since 2026-11-02 the count and alldifferent engine `card` (`src/card.rs`),
since 2026-11-06 the point step `structpoints` (`src/structpoints.rs`),
since 2026-11-12 the free-choice walk `freewalk`, since 2026-11-18 the
control split `ctlsplit`, since 2026-12-04 the two steps behind the
arithmetic pass, `structarithunfuse` and `structkara`, since
2026-12-05 the pairing pass `structpair` (`src/structpair.rs`), and since
2026-12-06 the count engine's read of counts as rows, `carddemand`
(`src/card.rs`; it acts only with `card` on, and the list still names its 0,
because tests and tools turn `card` back on alone on top of the list).
Since 2026-12-07 the matching pass is on, since 2026-12-11 cutting planes
and circuit enumeration, since 2026-12-14 wide gates and subsumed XOR
clauses, since 2026-12-20 the parts pass `structparts`
(`src/structparts.rs`), and since 2026-12-23 the five steps of 2026-12-21:
`structexcl`, `factortwin`, `structpartscut`, `freewalkswap` and
`carddemandcover` (3, both parts). Disable both extensions explicitly when testing the
original circuit or parity engine on its own. The stock kissat path is
`--structsym=0 --structparity=0 --structcount=0 --structarith=0
--structsort=0 --structdiv=0 --structdd=0 --gauss=0 --card=0
--structpoints=0 --freewalk=0 --ctlsplit=0 --structarithunfuse=0
--structkara=0 --factorsize=5 --factoreffort=50 --structpair=0
--carddemand=0 --structmatch=0 --structplanes=0 --structenum=0
--structenumwide=0 --gausssubsumed=0 --structparts=0 --structexcl=0
--factortwin=0 --structpartscut=0 --freewalkswap=0 --carddemandcover=0`, which
`tools/parity.py`
adds unless told `--structure` and the test helpers' `run`/`run_with_proof`
add always
(`tests/common/mod.rs`, `STOCK_PATH`); a test of the shipped defaults
uses `run_shipped`. **One kissat option has a default that is not
kissat's**: `factoreffort` is 0 since 2026-12-06 (kissat: 50), the owner's
call after the 2023 track was read, so variable addition runs in its first
round only. That is why the stock path names `--factoreffort=50`: without
it `tools/parity.py` and every test of exact counters would compare
another search with the C. (From 2026-12-04 to 12-06 the option that
differed was `factorsize`, 2 where kissat has 5; it is 5 again, and the
lists keep `--factorsize=5` so that a build of those days run through
today's lists is on the stock path too.) The two steps act only inside the arithmetic
pass, which the stock path has off; the lists name them all the same, so
that a test or tool that turns the pass back on alone (`--structarith=1`
on top of the stock path) still tests the pass without them. The helper
solvers of the passes and of the split run with `factor` off, so
neither option reaches them. The divider and square-root pass (`src/structdiv.rs`,
`structdiv`) has sub-solvers that, like the sorter's and the arithmetic
pass's, run with every `struct*` option, `gauss` and `card` off. A promoted default is exactly the measured
configuration; a change to a pass's budget or detection is a new
candidate and is measured before it ships. A pass may only add clauses to
the input (of any length since the transport fixing of 2026-10-11, the
empty clause included), never remove or rewrite one, so a model of the
extended formula is a model of the input and the search's DRAT proof is
a proof of the extended formula. Every added clause is logged in the
VeriPB proof before it is added; a derivation the proof cannot express
is not made. Detection may guess, the verification that follows may
not: a symmetry is used only after it was applied to every affected
clause and found in the clause set.

Rules the symmetry pass's later steps added (2026-10-11/12):

- **The clause set is the input plus what this pass derived.** A unit is
  an assignment; a longer derived clause goes into `Work::extra` and from
  then on every swap must map it onto the formula too, which is what the
  proof checker will demand of the witness. A symmetry of the input
  alone is not enough once a clause has been added.
- **The steps of a fixing are deleted from the proof** (`del id`) once
  its clause is derived, so no later witness has to map them. Only the
  kept clause stays in the core.
- **A matrix's columns are aligned to its first row.** An entry two rows
  share sits in the column of the first row's entry it is the image of.
  Any code that takes another row as the reference re-aligns the rows
  through `row_exchange` first (`shrink` does); comparing two rows
  column by column without that is wrong whenever rows share entries.
- **Budgets are tick counts the pass may reach, not allowances**, capped
  by the tick limit. `structmore` raises the symmetry pass's limit once,
  when a matrix is verified, for that detection and its fixings; a new
  detection starts only within `structticks`. Every loop that can run
  long charges its work and polls `over()`, which also publishes the
  work for the signal handler.
- **Pass order: parity, symmetry, counting.** The parity pass's red steps
  all come before any propagation of their units (a propagated unit on a
  variable a later flip moves would break that flip's witness), and a
  variable in any clause derived so far is never flipped. The counting
  pass is last, within `structcountticks` counted from where the others
  stopped: on a formula without its structure it spends whatever it is
  given, and it refutes from the input clauses alone.
- **Work in one piece is done only when the limit covers it.** A sort
  or a table per variable is charged when done and skipped (the step
  returns) when the remaining budget is smaller than its cost; a loop
  looks at the limits by work done since the last look, before any
  early `continue`.
- **The empty clause has its room before the refutation's first line**
  (bead `SAT-playground-8e2`, 2026-12-31). `Derived::add` pushes without
  asking the memory guard, and a push into a full list doubles it. So a
  pass that hands over the empty clause asks `Derived::room_for(1)` (or
  `structure::room_for` on the lists it holds while the writer is out of
  `derived`) before it writes the first proof line of its refutation, with
  a proof file and without one: room for one more derived clause and, with
  a proof, one more kept line. A "no" ends the pass as its own no-room
  ending (`status=no-room`, or `no-room for the empty clause` in its note):
  no line that derives the empty clause, nothing handed over, the search
  goes on. Where the number of clauses handed over is known only after the
  lines are written (the parts pass after a cut), ask for all of them after
  the writing and before the first one is handed: a "no" is then a stop,
  the lines stay derived and not kept. `room_for` grows each list as the
  pushes would have, so with no limit the run is the same. A new pass that
  refutes does the same; its tests refuse the question with
  `structure::RefuseRoomFor` (`testing::assert_no_empty_clause_without_its_room`)
  and sweep it under real limits with `tests/common/emptyroom.rs`.
- **The card engine (`src/card.rs`, `src/cardread.rs`, `src/gridread.rs`).** Its
  readers run last in the structure stage, because the stage's limits are tick
  counts to stop at and a reader that went earlier would use them up. In a read,
  each scan pays for its whole length first (`pay`) and a sum for its literals
  (`sum_fits`); a read that cannot pay ends with nothing. A read starts only when the
  look has room for what it last cost, and a network that must wait costs nothing.
  Work goes on the clocks at each poll, so a signal loses none, and a look's report
  numbers stay behind in `solver.card.s` while the state is out of the solver. A
  conflict from the engine goes through `propsearch::engine_conflict`, as one from
  propagation does. Root literals mark their networks in `card::flushing`, before they
  leave the trail. A run with a proof file has the engine only while the stream is
  alive (`card::start`; the parity engine has the same check since 2026-12-23,
  `gauss::init`, bead `SAT-playground-d96.98`), and every branch of the stage that
  drops the proof clears what the engines were given: `solver.gauss.xors` and
  `card.clear_for_lost_proof()`. The proof budget is decided the same with a proof
  file or without one.
  *Networks with counts as rows* (option `carddemand`, on by default since
  2026-12-06, the owner's call; beads `SAT-playground-d96.19` and `d96.21`;
  the stock option lists give `--carddemand=0`): a recovered count that wants two or more is a row
  there, against the at-most-one groups over its literals (the grid reader's
  columns and cliques of the input's pairs, the group with the most of the
  counts' literals first). They are no part of the looks: `card::demand` reads
  each once, at the root, before the first look, takes a contradiction and
  nothing else, counts its work on the work clock but not on the engine's share
  (`card_ticks`), and is a step the memory guard can drop (`room::Step::Demand`).
  They are built last in `card::build`, so that their cost takes nothing from
  the looks' networks, and they are not in the literal index. Two rules of the
  engine hold for them as for the looks' networks, and the review of 2026-12-06
  found both broken in the first version: the stage keeps the proof stream when
  the engine has networks of either kind (`State::has_networks`; with only
  these networks a proof file had switched the read off), and their build puts
  its work on the solver's clock at every poll (a signal in the build had lost
  all of it). A run the read
  does not refute has to be the run without the option, field for field, with
  the work higher by `build + ticks` of its `c card demand` line: after any
  change here, run `log/demand-2026-12-06/same2.sh`. A list of a reader that
  grows with what it finds asks first (`room::make_room`): the grid reader's
  list of what a literal excludes did not until 2026-12-06, and a run could die
  in the stage under a tight limit (`tests/room_steps.rs`,
  `the_grid_readers_list_costs_no_run_its_life`). The same holds for the
  engine's own lists: since 2026-12-21 every push of a Card or a network in
  `card::build` asks first (`push_card`, `push_net`); before, the list of
  Cards grew by plain doubling and a formula with 5,000 grids died in the
  stage under 28 MiB (`the_cover_choice_costs_no_run_its_life`).
- **The count reader reads by literal (bead `SAT-playground-d96.124`,
  2026-12-31; README, "Readings that do not depend on the signs of the
  variables").** A reader recognizes a structure under any renaming of the
  variables and under any exchange of the sign of a variable whose role
  allows it: either sign for an auxiliary variable of an encoding; for an
  input literal of a cardinality constraint, the constraint is then over the
  negated literal. Between literals that the clauses do not tell apart, the
  signs and the numbers of the literals are only the last tie-break, after
  what the formula says. In the diagram reading: (1) in an *ambiguous pair*
  (two literals fit each side of a node's input, those of the false side the
  negations of those of the true side) the literal with a clause back to the
  node comes first, (n v -side v -c) or (n v -c) (`d_pick`, `amb`); (2) at a
  two-way node, n -> (x ? c : -c), the child in the node's sign is read on,
  unless it has no clause back and its negation has one, and then neither is
  read from that node (`d_back`): in a counter written both ways the child
  with the clause back is the child of the node beside it too; (3) a diagram
  whose two bounds add up to less than its number of levels is read a second
  time with the sign of its last decided level the other way, and its counts
  are kept too when they add up to more (`finish_diagram`). The clauses back
  are looked up there only, and at a two-way node for the negation only when
  the node's own child has none: in a circuit of gates, a choice by them
  leads the reading down more gates (with them in every choice the reading
  cost 1.65 times as much on 15 copies of three circuit formulas of 2025, and
  on one its share for diagrams ran out, so that the parts pass read it
  again). The tests read every form in six copies, two with a random half of
  the signs exchanged (`tests/card_read.rs`, `variants`), and the 1-ZC
  counter in several sizes with signs exchanged
  (`a_counter_written_as_the_zc_files_reads_with_any_signs`). After a change
  to what a reader takes or how it chooses between literals: the toy
  counters of `log/signread-2026-12-31/toycheck.py` (`TOYGEN=zc_real.py`, 31
  copies of each of seven sizes, every one right), the three targets with
  signs exchanged (`log/fivedecided-2026-12-24/rename.py` with `flip`:
  `1-ZC-512-K-67` refuted through the gate in about the plain copy's time,
  models of `ContextModel_output_6_4_6` and `8_4_8` checked), and the census
  of the five tracks, old build against new (`census.py`, `compare.py` there):
  where the reader finds nothing its work may not grow measurably, and every
  formula where a reading or a line of a pass that uses it differs is read
  and explained.
- **The demand check's caps chosen to make the bound smallest
  (`src/cardcover.rs`; option `carddemandcover`, 3 by default since 2026-12-23, a bit mask:
  1 the maximal cliques, a greedy cover and a helper solver's cover, 2 the
  count reader's at-most-one constraints as caps; its own limit
  `carddemandcoverticks`; bead `SAT-playground-d96.51`; README, "Clique
  covers chosen to make the bound smallest").** It replaces only the choice
  of caps in `card::build_demand`: with the option at 0 the branch to
  `demand_covered` is not taken and the build is the build before, charge
  for charge (the edits there are the name `budget_stop`, the arguments
  that are passed on, and the memory questions of the next sentence). Every
  push of a Card or a network in `card::build` asks the memory guard first
  (`push_card`, `push_net`; `clause_row` and `count_card_of` return None on
  a refusal and the build ends): far from a limit the list grows as a push
  grows it, so the run is the run before. Ask per push, never for a bound
  on what a loop might add (a bound per candidate clause held 9 MiB too
  much on a complete graph of 512 literals: review round 2). (1) *What it may do to the run*: change
  which demand networks the read at the root adds up. The read is the
  check's own and takes a contradiction and nothing else, so a run it does
  not refute is the run without the option, field for field, with `ticks`
  and `work` higher by the difference of `build + ticks` of the two `c card
  demand` lines (one subtle exception, never seen: a formula on which the
  option makes a demand network where the check alone made none and the
  looks have none either would have the engine on until the read, and a
  flush of root literals before it adds a quarter of a tick per literal;
  the same-search check would show it). (2) *What makes a refutation right*
  is the read's exact arithmetic on the sum, as in the check: a cover is
  only a choice of what to add up. Every cap is an at-most-one constraint
  with the proof it has in the check (a clique by adding its pair clauses
  up, `Source::Clique` with the ids in the order (0,1), (0,2), (1,2), ...; a
  grid column; a pair clause; a count of the reader, `Source::Count`). Keep
  it that way: no cap may enter a network that is not one of these. The
  helper solver's cover is a guess and needs no proof; it is checked (B or
  fewer, every literal held) before it is used, and the read checks the sum.
  (3) *What decides what is found*: the candidates (maximal cliques of the
  pair graph over the counts' literals by Bron and Kerbosch with Tomita's
  pivot in a degeneracy order, the check's own grown cliques where that
  search was cut, the grid columns, the reader's at-most-one constraints),
  the pruning (repeated grid columns by a hash, then every candidate that
  is no maximal clique against the candidates that hold its rarest item;
  a grid column whose pairs are all input clauses is skipped only when the
  clique search ended by itself and cut no clique into pieces of 64, since
  a column across two pieces is in no candidate: review round 2,
  `a_column_across_the_pieces_of_a_cut_clique_stays_a_candidate`), the
  greedy cover (most uncovered items first; ties by length, then kind,
  then place), and the helper's question; none of it can make a
  refutation wrong. With no pair clause, no grid column and no reader's
  constraint over two items the step stops before it numbers the items. (4) *Work*: one meter; the card build's budget for all
  of it, and the choice's own limit for the clique search and the questions
  (`own=` of the line), counted from the choice's own work, not from the
  card build's counter. Every scan paid before it is done; a question is
  given at most a quarter of the own limit, what is left of it, and at most
  half of what is left of the card build's; its formula and the check of
  its answer are paid before it is asked; its work comes back on the clock
  through `parent_ticks`. The helper has kissat's simplification off: its
  preprocessing looks at the limit only between its steps. All tables but
  one are as large as the items (they are numbered densely); one table as
  large as the formula maps a literal to its number. (5) *Memory*: every table asked of `room::ask` before it
  is made (`Meter::tables`), the lists that grow with what is found (the
  cliques, the arena of the search, the candidates, the helper's clauses)
  through `room::try_make_room`, the helper through `room::helper`; a
  refusal ends the choice with no network (the read has nothing to read).
  (6) *Its line*, with the option on and `carddemand` on: `c card
  demandcover ...` (vertices, cliques, complete, candidates, amo, caps,
  amo_caps, nets, short, ruled_out, all, questions, found, none, unknown,
  shared, big, not_asked, no_room, own, work); with the option off the
  line is not printed. After any change: `cargo test --bin sat-solver
  cardcover` (once without `--release`), `cargo test --test
  carddemandcover`, `cargo test --release --test room_steps
  the_cover_choice`, the two targets of `log/covers-2026-12-21/` with every
  proof through `tools/proof_gate.py` (and `variants.py`: renamed and
  shuffled copies), the census of the 1,146 formulas
  (`log/covers-2026-12-21/census.py`), and the same-search check of the
  option against the build without it.
- **The number pass (`src/structnum.rs`).** One `Clock` holds all its work. It
  writes the solver's work clock and looks at the limit, the stop flag and the
  running part's allowance every 4,096 units. `pay` comes before the work it
  pays; a charge of 4,096 or more is one piece and is refused without room for
  it, and a refusal ends the pass as `stopped`, never as `read` with a step left
  out. The pass's own propagator pays into the same clock a literal, a
  two-literal clause and a look inside a long clause at a time, and keeps its
  position, so a cut literal is done again when the work goes on. Tables a
  variable are paid before they are allocated. Nothing is paid inside a loop
  over a hash table. Clauses are kept in the order found and written at the
  end, and only when a number under a count was read. `tools/number_read.py` is
  the pass's mirror: a change to what the pass reads goes into both, and
  `tools/number_pass_check.py catalog --proof` must show no difference. After
  such a change the 20 pyramid cells (`number_pass_check.py pyramid`) and the
  census of the 400 cells (`number_read.py census --solver`) come first, any
  timing after: a rule that looked right on two cells lost eight (2026-11-19).
  In the stage the pass comes after everything that stops at the base limit
  (the XOR reading is the last such): in front of it, its work used that limit
  up and two cells lost every XOR constraint. A new pass with work of its own
  goes behind the XOR reading for the same reason, and is checked with the
  same-search run (`log/sorted-bits-2026-11-18/same-search/`: all 400 cells
  with and without it under a conflict limit, the work-clock lines compared).
- **The weighing pass (`src/structweigh.rs`, `structweigh`, off by default).**
  It runs first in the stage, in front of every other pass, and also on
  formulas past `structclauses`, up to its own `structweighclauses`. That is
  against the letter of the rule just above (a new pass with work of its own
  goes behind the XOR reading), and for a reason: a model it builds makes
  every other pass needless, and on the puzzle's formulas the other passes
  take seconds to minutes. What makes the place safe:
  (1) its first test looks at the first two clauses and the variable count and
  is not charged, so on a formula that is not the puzzle the pass has done no
  work when the next pass starts and the run is the old one tick for tick;
  (2) where it reads further and then steps aside, the stage's base limits
  (`budget`, `more`) are taken again from where it stopped, as after the
  point step, so every later pass has the allowance it would have had, and the
  search is the old one with `ticks` and `work` higher by the pass's own work,
  exactly;
  (3) it derives nothing and touches nothing in the solver until its model has
  passed `freewalk::satisfies` on every clause of the input; the model then
  goes through `solver.freewalk.model`, the slot the free-choice walk uses.
  It reads the stage's buffer as parsed, not a `Formula`, and writes no proof,
  so it does not need the stage's proof file: it runs too when the proof goes
  to stdout or the stage's file beside the proof cannot be written, but only
  after the stage's question about memory (`room_for_the_passes`) was
  answered "yes". Past `structclauses` the buffer can be there for this pass
  alone. When no reading follows the pass there, or the pass has built its
  model, the buffer goes to the solver through `release`: piece by piece
  (`hand_over`), and held whole only where it becomes the control split's
  copy of the formula and a solver has room beside it (`room::helper`). A
  buffer that nothing reads afterwards is never held whole while the solver
  is loaded from it. One `Clock` holds its work (16
  units a tick; `pay` before the work; a refused charge ends the pass as
  `budget`). Every table of the pass is a `Table`, and none is made or grown
  without a look at `room`, or by an allocation that ends the run when it
  fails: a table whose length is known first comes from `room_for` or
  `filled`; a list that grows with what the pass finds (the short clauses
  kept while reading, the open clauses, the propagation's queue) grows
  through `push` or `room::try_make_room`. No `vec!`, `collect`, `to_vec`,
  `clone` or plain `push` on anything whose size comes from the formula. A
  `Table` is cut down to a page before it is freed. glibc gives a block of
  128 KB or more a mapping of its own, but raises that mark to the size of
  every such block that is freed, and tables of the solver below the mark
  then sit in its heap and cost more address space (a test formula: 27 MB
  after the pass freed megabytes whole, 23 with them given back small). The
  other passes of the stage free their tables whole; that is not measured. `tools/oddball_read.py` is its
  mirror and writes the toys of `tests/structweigh.rs` (`dump_the_toys`
  compares them byte for byte). After any change to it, re-check: `cargo test
  --test structweigh` (the declines must stay the same search; the limit
  sweep; the memory sweeps, a megabyte apart on three formulas) and `cargo test --test room_steps a_buffer_kept`
  (a formula past `structclauses` under real limits a megabyte apart, the
  pass on against off); the ten target formulas with each model through
  `tools/verify_sat.py` (`log/line3-oddball-2026-11-30/targets.sh`); the ten
  `ttf` formulas without a model for the same search (`ttfsame.py` there);
  and, when the first test or anything charged before a decline has changed,
  the 400 formulas with the option on against off (`same400.sh` there). A
  pass placed behind it must take its limits when it starts, never from a
  value computed before the weighing pass ran.
- **The tensor rank pass (`src/structtensor.rs`, `structtensor`, off by
  default).** It reads a formula that says "this constant tensor over GF(2)
  is a sum of t rank-one tensors", finds t + 1 linearly independent columns
  of a flattening, and asks a helper solver to refute the equations of
  those columns alone. It runs right behind the weighing pass and in front
  of every other pass, and also on formulas past `structclauses`, up to its
  own `structtensorclauses`. That is against the letter of the rule above (a
  new pass with work of its own goes behind the XOR reading), for the
  weighing pass's reason: a refutation makes every other pass needless.
  What makes the place safe:
  (1) its first test (`first_test`: the clause count is a multiple of eight,
  and each of the first eight clauses has two, three or four literals) is
  not charged and makes no table, so on a formula that fails it the pass has
  done no work when the next pass starts, and the run is the old one tick
  for tick. The walk over the clause lengths behind it makes no table
  either: the first table is made only after the counts of two-, three- and
  four-literal clauses fit the form (`counts`);
  (2) where it reads further and then steps aside, the stage's limits
  (`budget`, `more`) are taken after it, so every later pass has the
  allowance it would have had, and the search is the old one with `ticks`
  and `work` higher by the pass's own work, exactly;
  (3) it derives nothing unless it refutes: no unit, no clause, no model.
  **What a refutation rests on: the helper's refutation of the core, and the
  core is clauses of the buffer.** `pick` takes them by one walk over the
  buffer (a clause whose variables are all marked as variables of the chosen
  equations) and renames their variables by a one-to-one table; it never
  writes a clause from the reading's tables. The reading and the rank test
  only choose which clauses the helper sees, and the count that `pick`
  compares with (`status=check`) is a test of the reading, not what makes
  the answer right. Keep it so: a clause built from what the reader
  understood (an equation's constant, a product's inputs) would put the
  reader under the answer.
  **The helper** runs with the list `HELPER`: no inprocessing, no
  preprocessing, no variable addition, no pass and no engine, so that every
  line of its captured proof follows from the core by unit propagation. A
  new option that derives, rewrites or adds variables gets its 0 in that
  list, as in the parts pass's. The helper's seed is the run's seed.
  **The proof goes into the solver's own DRAT proof, not into the stage's
  VeriPB file** (that checker tests about 1,100 such lines a second, and a
  refutation of the targets has more than a million). `write` first deletes every clause
  of the formula that holds a variable of the core and is no clause of the
  core (drat-trim's unit propagation would otherwise walk thousands of
  clauses for every line: a factor variable of the 44 x 44 x 87 formula is
  in 3,828 products, at most 28 of them in the core), then writes the
  helper's lines with the formula's variable numbers; the stage then hands
  the solver the empty clause before the formula. Four rules follow.
  (a) The lines delete clauses of the formula, so they are written whole or
  not at all: `write` looks at the stop flag once, before its first line,
  and never again. A part of them followed by a search would be no proof of
  what the search finds. When the flag is up nothing is written, the empty
  clause is not handed over, and the run ends with no answer at the search's
  first look at the flag (`status=stopped at=proof`).
  (b) When this pass has refuted, no other pass of the stage derives
  anything: `derived.refuted` is set before the first of them, and every
  one of them is behind that test. The stage's files then hold no derived
  clause, are removed, and the DRAT proof is checked against the formula
  alone. A pass that is placed in front of this one has to derive nothing,
  as the weighing pass does, and a pass behind it that acts on a refuted
  formula breaks the proof.
  (c) The pass needs no file of the stage, so it also runs where the
  stage's proof file cannot be written and where the proof goes to stdout
  (the branch `!proof_ok`), and past `structclauses` (the overflow branch,
  where the buffer may be there for this pass alone and goes to the solver
  through `release` afterwards). Those are three call sites in
  `structure::run`; a change to one is made in all three. **Where the stage
  is on for this pass alone, a run in which the pass steps aside has to be
  the run with the stage off**, and one reader of the input is left then:
  the control split, whose copy the parse keeps only with the stage off
  (`prepare`). So the buffer becomes that copy on each of the three paths:
  `control::keep` at the stage's end, `release` past the clause limit, and
  `release` at the end of the branch without the stage's proof file when no
  other pass is on (`enabled_without_tensor`). With another pass on, that
  branch ends without a copy, as it did before this pass (bead
  `SAT-playground-d96.110`). The test
  `a_decline_leaves_the_control_split_its_formula` runs the split on all
  three paths.
  (d) The answer goes out through the application's end like the search's:
  a proof whose end cannot be written is no answer (`close_proof`, bead
  `SAT-playground-d96.106`), and a piece of it that cannot be written in the
  middle of the run ends the run. The test
  `a_refutation_of_the_pass_is_answered_only_with_its_whole_proof` holds
  that under file-size limits, for a proof of one piece and one of several.
  **Work.** One `Clock` (the pairing pass's, eight units a tick) holds the
  reading, the rank test and the choice of the core; each step is paid in
  one piece before it is done, and a charge the limit does not cover is
  refused whole (`status=limit at=<step>`). The helper's work clock is the
  pass's while it runs (`parent_ticks`), and it gets seven eighths of what
  is left once the proof's fixed part is set aside. The proof is work of the
  pass and is charged whole before the pass says "refuted", with a proof
  file or without one (`walk_cost`: two units a literal of the buffer for
  the walk that writes the deletions; `steps_cost`: a unit a literal and two
  a line); a refutation whose proof the limit does not cover is not used
  (`status=no-budget-for-proof`). The limit is `structtensorticks`, counted
  from where the stage stands, and within the run's tick limit (`cap`).
  **There is no limit on the number of terms.** A formula of the form whose
  flattening has rank above t and whose core the helper does not refute
  costs the whole limit (`status=open`); with six terms the helper needs
  about 1.0G ticks, with seven it did not refute the pass's own core in
  87.5G.
  **Memory.** Every table is a `structpair::Table` from `table` or
  `table_of`: paid, asked of `room`, made by an allocation that may fail,
  and cut down to a page before it is freed. The few plain lists are
  reserved with `try_reserve_exact` and hold at most t + 1 entries or one
  entry a column. A "no" ends the pass as `status=no-room at=<step>`, in a
  guard of its own (`room::pass`), so that nothing else is switched off. The
  helper is made only with room for it (`room::helper`).
  **The line.** `c structtensor status=<s> [at=<step>] [rank=<r>]
  [conflicts= helper=] [steps= proof=] [terms= dims= axis= columns= rows=
  equations= clauses= vars=] work=<ticks> ms=<n>`. The statuses:
  `not-a-tensor` (with `at=`: `first-clauses`, `lengths`, `counts` or the
  test of the reading that failed), `rank-within-bound`, `refuted`, `open`,
  `limit`, `no-budget-for-proof`, `no-room`, `stopped`, `size`, `check`,
  `core-has-model` (the last two never should come up: they say the reading
  is wrong, and the pass derives nothing), and from the stage `overflow`,
  `skipped` and `no-room where=buffer|stage`. The line at the first test has
  no `ms` field and `work=0`.
  **The mirror.** `tools/tensor_read.py` is the reading a second time, in
  Python and with other data structures; it writes toys (`gen`), renames and
  shuffles a file (`shuffle`), and holds the pass's line against its own
  reading (`check`). It names the classes and the indices in the pass's
  order (the variables of the first equation's first product by their
  numbers), so that both choose the same flattening when two need equally
  many rows.
  After any change to the pass, re-check: `cargo test --test structtensor`
  and the module's unit tests, once without `--release` (the declines must
  stay the same search; the sweep of the work limit, which has to accept a
  cut at exactly the limit and the up to seven units below a tick; the two
  memory sweeps a megabyte apart); `tools/tensor_read.py check` on toys of
  every kind and on a renamed, shuffled and sign-flipped copy of each, and on
  the real files (the two targets, `Nb51T6` and `Nb52T6` of 2021 and 2022,
  and the `mp1-Nb` formulas, where it must say `rank-within-bound`); the two
  targets with their proofs through `tools/proof_gate.py`; and, when the
  first test or anything that is charged before a decline has changed, the
  census of the 1,146 formulas and the same-search check
  (`log/tensor-2026-12-23/scripts/census.py`, `same.py`).
- **The pairing pass (`src/structpair.rs`, `structpair`, on by default since
  2026-12-05, the owner's call after the run on both tracks; the stock path
  gives `--structpair=0`, since with every other pass off the stage would
  run for this pass alone; a test that compares a run with the pass to the
  same run without it gives the 0 itself, as the helper of
  `tests/structpair.rs` does).**
  It refutes by "things that pair up, and an odd number of them": groups of
  literals of which exactly one is true, read off the formula by unit
  propagation alone, picked so that every variable is used an even number of
  times while an odd number of ones is asked for. It is `tools/pair-parity`
  (the analysis) and `tools/pair_parity.py` (the proof) ported step for step,
  and those two are its mirrors: a change to what the pass finds goes into the
  tools too, and `tools/pair_pass_check.py` must show no difference (every
  count equal, the tool's `work` equal to the pass's `watched`, and on the
  stock path the proof file equal byte for byte).
  (1) *Its place*: behind the XOR reading for the parity engine and in front
  of the number pass, as the rule for a pass with work of its own asks. It
  takes its limit when it starts (`structpairticks`), is skipped when an
  earlier pass refuted the formula or the stop flag is up, and does not run
  where the stage has no file for its proof or past `structclauses`. Every
  pass behind it takes its own limit when it starts.
  (2) *What it may do to the run*: hand over the empty clause, as the counting
  pass does, and nothing else. It does that only after its own check (every
  clause of the proof tried by propagation, as the checker will try it, and
  the sum counted directly), after every line of the proof was written, and
  after the writer was flushed (`structproof::Writer::flush`): a line that
  only sits in the writer's buffer is not written. A failed write is
  `proof-failed` and no refutation. The whole proof is paid in one piece and
  its buffers are made before its first line, so the work limit and the
  memory guard cannot cut it in the middle; and it is paid with a proof file
  or without one, so the pass's verdict and its work do not depend on a
  proof being asked for. In every other case the pass
  derives nothing and writes nothing, and the search is the one without it
  with `ticks` and `work` higher by the pass's own work, exactly. Where the
  formula's units or failed literals alone refute the formula it says
  `root-conflict` and steps aside.
  (3) *Work*: one `Clock` for all of it, the propagator's too. A unit is a
  watched clause looked at, a literal looked at inside a clause, an entry of
  a list walked or written, or 64 bytes of a table made or wiped; eight units
  are a tick (`UNITS_PER_TICK`; the module says why eight). `pay` comes
  before the work; a charge the limit does not cover is refused whole, so the
  pass's work never passes its limit, and a refusal ends the pass as `limit`
  with the step in `where=`, never as a result with a step left out. The
  stop flag is read every 4,096 units. No wall clock, and no hash table of
  the standard library anywhere in the pass (the groups are told apart by a
  table of its own that is never walked). The tool's time limit and its cap
  of 300 million stored entries are not in the pass.
  (4) *Memory*: every table whose size comes from the formula is asked for in
  one question (`fixed_bytes`) and all of them are made at once, before any
  work, so that what grows later asks on top of them. What grows with the
  pass's findings (what follows from each literal, which can be the square
  of the formula; the groups; the rows of the elimination; the watch lists)
  grows through `room::try_make_room` or is made by `table` (`room::ask`,
  then an allocation that may fail). No `vec!`, `collect`, `to_vec`, `clone`
  or plain `push` on anything whose size comes from the formula or from the
  findings. A "no" ends every loop at once (`?` on `End`) and the pass ends
  as `no-room`. It runs in a guard of its own (`room::pass` around it in the
  stage), so a "no" to one of its questions lowers the stop flag again when
  it is over and the passes behind it run as without it. Tables are given
  back small, as the weighing pass's are; a table cut down in the middle of
  the pass goes through `Table::fit`, never `shrink_to_fit` (a list that
  came out empty would be freed whole there).
  (5) *Its line*, whenever the option is on: `c structpair status=...` in the
  tool's form, with `watched` (the tool's `work`) and `work` (the ticks the
  pass added to the solver's clock, exactly). Statuses: `refuted`,
  `root-conflict`, `none`; `limit` (`where=` the step, or `size` for a
  formula past the pass's 31-bit numbers); `no-room` (`where=` the step, or
  `stage`, `buffer`, `start`); `stopped`; `proof-failed`; `check-failed`
  (never seen: the pass's own check of its result failed); and for a pass
  that did not run `overflow`, `off where=no-proof-file`, `skipped
  where=refuted-before|model-built`.
  After any change to it, re-check: `cargo test --bin sat-solver structpair`
  (the limit sweeps unit by unit, the proof on a file that takes no byte) and
  `cargo test --test structpair` (the toys with their proofs through the
  gate, renamed copies, a tampered proof, the limit sweeps through the
  options, an untidy file, the declines as the same search, the memory
  sweeps a megabyte apart on the stock path and the shipped defaults); `python3
  tools/pair_pass_check.py selftest --solver target/release/sat-solver`; the
  ten weighing formulas without a model and their renamed copies with
  `pair_pass_check.py run --proof`, alone and with `--defaults`
  (`log/pair-pass-2026-12-02/targets.txt`: 30 of 30 `same`, gate `ok`); and
  the same search on real formulas where it refutes nothing
  (`log/pair-pass-2026-12-02/samesearch.py`). After a change to what is
  charged, the thirty runs' `work` again against the default limit (the
  largest was 66.5 million ticks of 100 million when the pass was built).
- **The matching pass (`src/structmatch.rs`, `structmatch`, on by default
  since 2026-12-07, and the stock option lists give `--structmatch=0`; beads
  `SAT-playground-d96.24` and `d96.27`; README, "The matching pass").** A
  test of it that means "off" has to give the 0 by name (`tests/structmatch.rs`
  does it in its helper `solve`). Behind the
  pairing pass in the stage, and built like it: it derives nothing unless it
  refutes, every line of its proof is then in the stage's stream before the
  empty clause is handed over, it has a limit of its own taken when it starts
  (`structmatchticks`) and a guard of its own. Its work clock and its tables
  are the pairing pass's (`structpair::Clock`, `Table`, `table`, `grow`): a
  charge before the work it pays for, a large piece refused whole, every
  table asked of the memory guard before it is made. Three things are its
  own. (1) It reads the file as written: nothing is propagated first, and a
  clause with a literal twice or with x and not x is neither a row nor a
  pair (its proof constraint is not the clause). (2) What makes "refuted"
  right is the check in `witness`, which uses the file and the list of rows
  and not the matching: the rows are clauses that share no literal, every
  two literals of a column are a pair clause read again, the columns are
  fewer than the rows. A change to how rows, columns or the matching are
  chosen cannot make the pass wrong while that check stands: keep it
  independent of them. (3) A column grows by a literal of a row that has
  none in it yet before one of a row that has. Without that rule "one chair
  a guest" pair clauses make columns out of one row's literals; the first
  version missed 11 formulas the counting pass refutes for it. The counting
  pass (`structcount`) makes the same kind of argument and stays: it refutes
  two chessboard formulas this pass does not. After any change: `cargo test
  --bin sat-solver structmatch`, `cargo test --test structmatch`, and
  `bash log/match-2026-12-06/check.sh TAG SNAPSHOT` on a frozen build (the
  option off against the build before, the census of the three tracks, the
  22 formulas with their proofs through the gate, the same search where it
  refutes nothing), then `census_report.py --first` against the census
  before the change.
- **The tight sets of the matching pass (`src/structmatch.rs`, from `Tight`
  to `emit`; options `structmatchtight`, 0 off, 1 rounds with no free
  column, 2 every tight set; option 1 on by default since 2026-12-27, the
  owner's call, bead `SAT-playground-d96.52.1`; `structmatchtightrounds` 4 and
  `structmatchtightticks` 20,000K; bead `SAT-playground-d96.52`; README, "A
  tight Hall set in the matching pass").** A tight set is a set T of rows
  whose literals lie in exactly |T| columns. (1) *Where it runs*: inside the
  matching pass, after its matching, and only when that matching leaves no
  row out, so a refutation of the pass is never changed or put off. With the
  option 0 none of its code runs and nothing of it is printed: the build is
  the build before. (2) *What it may do to the run*: hand the search
  two-literal clauses (two literals of one row of T that lie in different
  columns and have no pair clause in the file) and units (the negation of a
  literal of a column of M(T), the columns matched to T, that lies in a row
  outside T), each derived in the stage's VeriPB stream before it is handed.
  Nothing else. Where it hands nothing the search is the one without it,
  with `ticks` and `work` higher by `tight_work` exactly. (3) *What makes
  the clauses right* is the check in `tight_set`, made from the file and the
  list of rows alone: the rows of T are clauses of the file, none twice and
  none with a literal twice, that share no literal; every literal of them is
  in a column; together they lie in exactly |T| columns; and every two
  literals of one of those columns are a pair clause of the file, read
  again. The matching, the search from the free columns, the row choices
  and the rounds only decide which T is tried: keep the check independent of
  them, and a change to any of them can only change what is found. (4) *The
  proof*: each column's at-most-one constraint as `write_proof` writes it;
  E, their sum (a column of one literal is the axiom of its negation); the
  sums R of the rows over a heap tree, bottom up; G(1) = E, G(v) = G(v/2) +
  R of v's sibling, so that the G of a row's leaf is E plus every other row
  of T ("at most one literal of this row", once the axioms of the literals
  of (b) are added to E, which the set's first line does when it has both
  kinds of clause); a two-literal clause is a `rup` line with that G as its
  hint; a unit is a `rup` line with the hint U = R(1) + E. Count every line
  and every term and pay for them before the first line is written
  (`hand`), with a proof file or without one; delete the intermediate lines
  afterwards, 1,024 to a line. The tree keeps the proof linear in |T|: a
  line for each row that adds up every other row instead costs the square
  of |T| terms a set. (5) *Work*: the pass's `Clock` goes on; the
  extension's own limit is taken where the matching ends
  (`Clock::limit_from_here`) and is capped by the run's own limit. The
  alternative row choice (`alt_order`) first computes a bound on its own
  work (for every literal the square of the candidates it is in, a heap
  step each); when the bound passes what is left of the limit, the tight
  sets end there at their limit, in a step of their own (`tight=limit
  tight_where=tight-alt-bound`). That is the one gate that can cut past the
  whole work (the bound is more than the work, and is known before it), and
  the limit sweep test checks that no other gate does. (6) *Memory*: every
  table through `ttable`, `ttable_of` and `tgrow`, the room for everything
  the hand-over holds (192 bytes a clause, 32 a literal) asked in one piece
  before the first proof line; a "no" ends the extension as `no-room` and
  keeps the sets handed before. On small formulas the stage's own question
  for its passes covers the extension's, so a sweep of real limits seldom
  reaches it; the unit test that answers each question "no" in turn through
  the test hook `may_ask` (the thread-local `TIGHT_NO_AT`) is the
  extension's memory test, and every new question goes through that hook.
  (7) *Rounds*: a round that hands clauses leaves its rows out of the rounds
  after it; a later round reads the clauses left with the pass's own row
  rule, and when that hands nothing, with the alternative choice (the
  candidate that shares a literal with the fewest other candidates first).
  A round that hands nothing with either choice ends the rounds: a later
  round reads the whole formula again, and where nothing is found those
  reads were most of the extension's cost. A later round's matching that
  leaves a row out ends the extension as `short` (nothing is refuted there;
  the formula then has no model, and the search is left to show it). A
  clause handed in an earlier round, a pair one of whose literals a handed
  unit makes false, and a unit handed before are not handed again (`Seen`;
  sgen1 and sgen3 have 7 and 9 such repeats). (8) *Its fields* on the pass's
  line, whenever the option is on: `tight` (`none`, `handed`, `short`, or
  `limit`, `stopped`, `no-room`, `check-failed`, `proof-failed` with
  `tight_where=` the step), `tight_rounds`, `tight_alt`, `tight_sets`,
  `tight_rows`, `tight_pairs`, `tight_units`, `tight_lines`, `tight_work`
  (part of `work`); and the stage's note "matching: N tight sets ..." when
  something was handed. After any change: `cargo test --bin sat-solver
  structmatch` (once without `--release` too), `cargo test --test
  structmatch` (the toys with their proofs through VeriPB, sgen1 and sgen3
  with their proofs, the limit sweeps, the memory hook, option 0 against
  the run without it), the independent check
  `log/tight-2026-12-26/fuzz/fuzz.py` (small structured formulas against
  all their models, tampered copies of the targets through VeriPB), then on
  a frozen build the same search where it hands nothing
  (`log/tight-2026-12-26/same/same.py`, both modes, every formula of the
  three tracks to 2,000 conflicts). Since it is on by default (option 1,
  2026-12-27), `--structmatchtight=0` is in every stock option list and in
  the helper solvers' lists, and the pass's tests give the option by name
  (their helper `solve` names `--structmatchtight=0`, and a test of the tight
  sets names 1 or 2).
- **The column clauses of the tight sets and their units (`src/structmatch.rs`,
  `Lift` to `write_conflict`, with `hand_own` and the branches for the step in
  `rounds`, `tight_set` and `hand`; option `structmatchlift`, 0 off, 1 the
  column clauses and the units, 2 the units alone, 2 by default since
  2026-12-28, the owner's call, bead `d96.134.2`; `structmatchliftticks` 60,000K; bead `SAT-playground-d96.134`; README,
  "Column clauses and their implied units in the tight sets").** For a tight
  set T, S_c is the set of literals of column c of M(T) that lie in rows of T.
  (1) *Where it runs*: inside the tight sets (`structmatchtight` 1 or 2), on
  every tight set they take, after that set's own check. With the option 0
  none of its code runs, no table of it is made and none of its fields is
  printed: the build is the build before, and `tools/as_baseline.py` says so
  (100 of 100 medium formulas, 9 of 9 on the stock path). (2) *What it may do
  to the run*: hand the search, for each column c, the unit x when S_c is the
  one literal x; every literal g for which each x of S_c has a two-literal
  clause (¬x ∨ g) in the formula the round reads (a guard); and with option 1
  the clause of S_c itself (the column clause), unless a known unit satisfies
  it, it is a row of T, a clause of (a) or a clause handed before, or a clause
  of the formula has exactly its literals. A unit that is a unit clause of the input, or that was
  handed before (a guard, a column's one literal, or a unit ¬x of (b)), is
  not handed again. After a set that handed a unit, the next round
  reads the formula as unit propagation from every known unit leaves it (the
  shortened formula, `shorten`), finds its rows and columns there and matches
  again; a matching there that leaves a row out refutes the formula
  (`refute`), and so does a conflict of that propagation (`refute_conflict`).
  Nothing else. Where it hands nothing the search is the one without it,
  with `ticks`, `work` and `tight_work` higher by `lift_work` exactly. (3)
  *What makes it right*: a column clause and its guards follow from the tight
  set's own check (keep it before the step, and independent of what the
  matching and the rounds chose); every guard's clauses are clauses of the
  formula the round reads, found by `pair` on that formula; on a shortened
  formula every clause the lines name is derived first, and `Book::close`
  checks each derivation from the input and the trail alone (a shortened
  clause is its input clause less the literals the units make false, none of
  them true; a unit of the propagation has every other literal of its reason
  false by a unit set before it); a refutation there rests on the pass's own
  `witness` check of the shortened formula. (4) *The proof*: a column's line is
  R(root) + Σ over the other columns c' of A(c'), where A(c') is the column's
  at-most-one constraint plus the axioms (x ≥ 0) of its literals outside T,
  summed over a balanced tree of the columns (`ColTree`), so the lines stay
  linear in the number of columns; a guard is a `rup` line whose hints are its
  clauses (¬x ∨ g) and its column's line; a column's one literal is that
  line. A clause of the shortened formula is a `pol` line, its input clause
  plus the unit lines of the literals it lost; a unit of the propagation is a
  `pol` line, its reason plus the unit lines of the reason's other literals.
  The refutation is `write_proof` on the shortened formula, with the line ids
  of the clauses it names given by `Names`; a conflict is the `pol` sum of the
  false clause and its literals' units (or of the two clashing units)
  followed by `rup >= 1`. Count every line and term and pay for them before
  the first line is written (`hand_own`, `refute`, `refute_conflict`), with a
  proof file or without one; delete the intermediate lines afterwards. (5)
  *Work*: before the first shortened read, every piece of the step runs
  between `Lift::begin` and `Lift::end`, under what is left of the step's own
  limit (`Clock::room_from_here`); the tight sets then get their own room
  back, moved on by what the piece did, so that they do what they do with
  the step off. From the first shortened read on (`Lift::since`), all of the
  tight sets' work is the step's and runs under its limit. A cut ends the
  tight sets as their own limit does (`tight=limit`, `tight_where` the step
  that was cut): the set under way is dropped whole, and what earlier sets
  handed stays. The run's own limit caps both. (6) *Memory*: every table
  through `ttable`, `ttable_of`, `tgrow` or `tvec`, and the room for
  everything the hand-over holds asked in one piece before the first line;
  every question goes through the test hook `may_ask`, and the unit test
  that answers each question "no" in turn covers the step's questions too.
  (7) *Its fields* on the pass's line, whenever the option is on and the
  tight sets ran: `lift_clauses`, `lift_units`, `lift_reads`, `lift_fixed`
  and `lift_shortened` (of the last shortened read), `lift_witness_rows` and
  `lift_witness_columns` (when it refuted), `lift_lines` (part of
  `tight_lines`) and `lift_work` (part of `tight_work`); `tight=refuted` when
  the step refuted the formula; and the stage's note "matching: the tight
  sets' column clauses ...". After any change: `cargo test --bin sat-solver
  structmatch` (once without `--release`), `cargo test --test structmatch`
  (the relativized pigeonhole formulas, generated and `rphp_p14_r14`,
  `rphp_p20_r20` of the tracks, with their proofs through the gate, renamed
  copies with a third or half of the signs flipped, the toy of the counting
  arguments, where the tight sets' own units are the guards and the step
  hands no unit, the satisfiable toys with every line through VeriPB,
  option 0 against the run without it, the sweep of the step's limit, the
  sweep of real memory limits), then on a
  frozen build `tools/as_baseline.py` with the option 0 against the build
  before, and the same search where it hands nothing
  (`log/lift-2026-12-27/same/same.py`, to 2,000 conflicts: every formula of
  the census `log/census-2026-12-27/census.tsv` on which the default's tight
  sets take a set, 64 of the 1,850 of 2021 to 2025, and a sample of those on
  which only option 2 of the tight sets takes one, with that option as the
  base as well). Since it is on by default (option 2, 2026-12-28),
  `--structmatchlift=0` is in every stock option list and in the helper
  solvers' lists, and the pass's tests give the option by name (their helper
  `solve` names `--structmatchlift=0`, and a test of the step names 1 or 2).
- **The matching with implied "not both" clauses (`src/structexcl.rs`, the
  probing; `src/structmatch.rs` `excl_work`, the rest; option `structexcl`,
  on by default since 2026-12-23, with its own limit `structexclticks`; bead
  `SAT-playground-d96.47`; README, "Implied 'not both' clauses for the
  matching pass").** A step of the stage right behind the matching pass,
  with a guard of its own, skipped where an earlier pass refuted the
  formula. It takes the matching pass's rows (steps 1 and 2 of that pass,
  the same code), sets every row literal true at the root and propagates
  over every clause of the input but the rows of three or more literals,
  and keeps, for every row literal that comes out false, the pair "not
  both"; a literal whose setting runs into a conflict is failed and gets no
  column. The columns come from the file's pairs and these, first by the
  matching pass's own rule and, when that matching is not short, by the
  second rule (a column grows by the open candidate that excludes the most
  other open candidates). (1) *What it may do to the run*: hand over the
  empty clause, after every line of its proof was written and the writer
  flushed, as the matching pass does. Nothing else: in every other case the
  search is the one without the step, with `ticks` and `work` higher by
  the `work` of its line, exactly. Where the input's units run into a
  conflict at the root it says `root-conflict` and steps aside. (2) *What
  makes "refuted" right* is the matching pass's check in `witness` (rows
  that share no literal, fewer columns than rows, every file pair read
  again from the file) and, for what is not in the file, `recheck`: every
  implied pair and every failed literal of the witness is derived again by
  unit propagation over **every** clause of the input, with the pairing
  pass's propagator (`structpair::Checker`), which knows nothing of the
  probing. That is the same test VeriPB makes of the proof's `rup` lines,
  and without a proof file it is the only one. Keep the check independent
  of the probing, of the covers and of the matching: a change to which
  clauses the probing leaves out, to the covers or to the row selection can
  then only change what is found. (3) *Which clauses the probing leaves
  out decides what is found, not whether it is right*: every pair found
  follows from a subset of the clauses, and so from all of them. Leaving
  the rows of three or more literals out is what keeps the chessboards'
  columns whole; leaving every row out (the rows of two literals include
  the counters' own clauses) loses them all; propagating through every
  clause spoils the chessboards' cliques (README). (4) *The proof*: the
  failed literals' "not x" and the implied pairs' "not both" as `rup`
  lines first, then the matching pass's lines with those ids in place of
  pair clauses, a failed literal's "not x" added into the sum (it is in no
  column). All of it is paid in one piece before the first line, with a
  proof file or without one. (5) *Work and memory* as the matching pass's:
  one `Clock`; every table asked of `room` before it is made; the list of
  pairs found and the witness's lists grow through `grow`; a refusal ends
  the step as `no-room`. The prober's own propagator pays a watch list
  when its literal is taken off the trail and a look inside a long clause
  one at a time, as the pairing pass's does. (6) *Its line*, whenever the
  option is on: `c structexcl status=...` with `work` the ticks it added to
  the solver's clock. Statuses: `refuted`, `none`, `root-conflict`,
  `limit` (`where=` the step), `stopped`, `no-room`, `proof-failed`,
  `check-failed` (never seen: the check turned down the claim); and for a
  step that did not run `skipped where=refuted-before|model-built`,
  `overflow`, `off where=no-proof-file`, `no-room where=stage|buffer`. With
  the option off the build is the build before: the matching pass's
  functions were split (`rows`, `columns`, `cover`) and given the branch
  for a literal with no column, which the pass alone never takes. After
  any change: `cargo test --bin sat-solver structexcl structmatch` (once
  without `--release` too), `cargo test --test structexcl` (the toys
  through the gate, renamed copies, a tampered proof, the declines as the
  same search, the limit sweeps, the memory sweeps a megabyte apart), the
  ten target formulas of `log/implied-2026-12-21/try/targets.txt` with
  every proof through `tools/proof_gate.py`, the census of the 1,146
  formulas (`log/implied-2026-12-21/census.py`), and the same search where
  the step refutes nothing on a frozen build.
- **The step's third cover** (`src/structmatch.rs` `cover_cliques` and
  `third_cover`; option `structexclclique`, on by default since 2026-12-30
  (bead `SAT-playground-d96.134.6`), with its own limit
  `structexclcliqueticks`; bead `SAT-playground-d96.134.4`; README,
  "The third cover: columns as the largest cliques"). (1) *Where it runs*:
  only when the first cover's matching leaves no row out, and before the
  second cover. Its room is its own, on top of the step's and within the
  run's own limit; after it the step's room is what it was, moved on by
  what the cover did (`room_from_here(saved, cap)`), so that the second
  cover does exactly what it does without it. At its own limit, or at a size
  its 32-bit tables do not hold, the step goes on to the second cover
  (`end3=limit|size`); a stop flag or a "no" about memory ends the step, as
  anywhere in it. Never let the third cover take room from the step's own
  limit: on the formulas it is for, the second cover uses the step's whole
  limit. (2) *What makes "refuted" right* is not the cover: it only chooses
  the columns, and the witness, its check from the file and `recheck` are
  the step's own (above). A cover that puts two literals that do not
  exclude each other into one column cannot make a wrong refutation; the
  check turns the claim down. Keep it that way. (3) *Its rule*: the
  partners every two partners share are counted once a pair (the count
  stored at both places of the pair); every row literal that is not failed
  is a seed, most partners first; its partners are taken by most partners
  shared with the seed, then most partners, then the literal, each one
  joining when it excludes every member so far; the cliques make the
  columns largest first (of one size, the one whose members have the
  fewest partners in all, then the one grown first), a literal in the
  first clique that holds it. Two other rules were measured and lost on
  the `satch2ways` formulas (README). Grown order alone broke ties by the
  literals' numbers in effect: it refuted 12 of 40 renamed copies of the
  four `satch2ways` targets, the partner sums 37 (the other three lose a
  row of the Hall set in the matching pass's choice of rows). A tie rule
  is tested on renamed copies (`log/excl3-2026-12-30/rules3.py` replays a
  rule on the step's graph; `variants3.py` runs the copies). (4) *Work and memory*: every table asked of `room` before it is
  made, the members' list grown through `grow`; the shared counts paid by
  pair, `deg(z) + 2 + log`; a seed its sort and two looks at each partner; a
  member its partners and the candidates left. (5) *Its line*: the step's
  line gains `columns3`, `largest_column3`, `matched3`, `end3` and `work3`
  (its ticks) between `matched` and `columns2`, only where it ran; the
  step's `work` includes its work. With the option off the build is the
  build before. After any change: `cargo test --bin sat-solver
  third_cover coded_holes` (once without `--release` too), `cargo test
  --test structexcl third short_of_memory`, the four `satch2ways` targets
  with every proof through `tools/proof_gate.py`, the census of the 1,850
  formulas of 2021 to 2025 in both arms (`log/excl3-2026-12-30/census3.py`)
  and the same search where it finds nothing (`samesearch3.py`).
- **Cancellation of sums over cliques** (`src/structcancel.rs`,
  `structcancel`, on by default since 2026-12-28, the owner's call, bead
  `SAT-playground-d96.134`, the flip `d96.134.2`). It runs
  after the implied exclusions, on input clauses alone. It can hand the
  empty clause. On a decline it adds only its own ticks to the work clock.
  Keep these rules when changing it.
  1. A clique is a set of literals with a binary exclusion clause for
     every pair. Ignore tautologies and clauses with repeated literals.
     For an entry `(¬x ∨ R)`, both x and every literal in R must occur
     in some clique to contribute to a surviving inequality. Test the
     necessary condition that each has a binary exclusion partner. Count
     entries before allocating the two indexes. Use signed literals, no
     clause width cutoff, and confirm equal remainders as sets. The hash
     only selects candidates. Use the same check for pair lookups.
  2. Each greedy clique G with a common R gives `ΣG ≤ ΣR`, where each sum
     counts true literals. Count the occurrences of each literal on the
     left minus those on the right. For a negative balance, drop all
     remaining inequalities with that literal on the right. Update both
     sides and check the balance again when taking a literal from the
     pending list. This can discard a useful subset. Only the final
     nonnegative balances justify a conclusion.
  3. Before writing, `check` reconstructs the premises from the original
     clause numbers. For each member, remove its negation and compare
     the sorted remainder. Verify every pair in the file. Recompute all
     balances and confirm a clause of positive balances or both signs of
     one variable. A failed check hands nothing. Keep these checks
     independent of the grouping, clique selection and cancellation.
  4. Derive the at-most-one constraint (at most one member true) by
     induction from the pairs. At step t, multiply the previous bound by
     t − 1, add the t new pairs and divide by t. In the last step use
     the t implications in place of the pairs. Sum the bounds in batches
     of at most 1,024, derive the empty clause by unit propagation with
     the sum and, when needed, the input clause as hints. Delete the
     intermediate lines in batches. Flush before handing the empty
     clause. A failed write ends the pass and marks the proof as failed.
  5. Keep the separate memory guard and the pairing pass's work clock
     (eight work units per tick). Pay before a scan, allocation or lookup,
     including every collision. Each growing table goes through
     `may_ask` and the memory guard. Before the first proof line, reserve
     the buffers and handover space and pay for all lines and terms with
     or without a proof file. Check the plan against the writer's counters
     in debug builds. The limit `structcancelticks` is in thousands of
     ticks from entry, subject to the run's remaining allowance.
  6. The line `c structcancel` records eligible entries, groups with
     distinct members, constraints, surviving constraints (`kept`),
     literals with positive balance (`forced`), the conflicting clause's
     length (`row`) or both signs (`both`), proof lines and terms, work
     units (`units`) and whole ticks (`work`). A limit can leave partial
     counts. Check `status` and `where` first. Re-run
     `cargo test --bin sat-solver structcancel` and
     `cargo test --test structcancel` with debug assertions and again
     in release. Check both the proof gate and the search with the
     option off. Since it is on by default (2026-12-28), `--structcancel=0`
     is in every stock option list and in the helper solvers' lists, and
     the pass's tests give the 0 by name (their helper `solve` names
     `--structcancel=0` on the shipped defaults, and a test of the pass
     names 1).
- **The relaxed-rows pass (`src/structrelax.rs`; `structrelax`, `structrelaxticks`,
  `structrelaxtight`; off by default; beads `SAT-playground-d96.76`, `d96.77`;
  README, "Rows of relaxed constraints under a budget").**
  BINDING for any edit of the pass. (1) *Where it runs.* A pass of the stage, behind the
  pairing pass, the matching pass and its exclusion step, in front of the
  number pass; skipped where an earlier pass refuted; a work limit of its own
  (`structrelaxticks`, counted from where the stage stands) and a guard of its
  own. It prints one line `c structrelax status=...` whenever the option is
  on, on every path of the stage (buffer overflow, no room, a model built,
  refuted before). The incremental test mode (`--inccnf=1`) turns it off with
  the other options of the stage (`assume::inccnf_options`).
  (2) *What it may do to the run.* Two things and no other:
  hand over the empty clause when a budget is below its bound; and with
  `structrelaxtight` 1 or 2, hand over the clauses that hold when the first
  budget equal to its bound is found. Both only after `recheck` passed and
  every line of the proof reached the file (`flush`), every clause with the
  number of its proof line. The empty clause goes through `Derived::add`; the
  clauses for the search go through `Derived::add_all`, all together or not
  at all. In every other case `derived` and `derived.last_var` are untouched;
  the one exception is a pass that ends after lines were written (the stop
  flag, or no memory for the hand-over): the variables those lines define
  stay taken.
  (3) *Reading by
  meaning.* No variable number, clause position or name is used; a renamed
  and shuffled copy reads the same. The reading's tables are a heuristic and
  nothing they say is trusted. (4) *The check before the claim* (`recheck`)
  uses the stage's propagator for checks (`structpair::Checker`: every clause
  of the formula, unit propagation from the root) and not the reading's
  tables: the rows' relaxation literals are distinct inputs of the budget;
  every pattern is in exactly one set; the bound is rows less sets; the bound
  is at least m for a refutation and m - 1 for a budget equal to it (m true
  inputs force the budget's output); the output is false at the root; every
  two patterns of a set conflict; every case of every node's count up to m
  conflicts. **A clause handed over without a proof file rests on `recheck`
  alone, so a new kind of derived clause needs its facts there first.**
  **A cover of more sets than rows is no bound** (`Split::bound` is `None`):
  such a budget is neither below a bound nor equal to one, whatever its
  number, the pass says `loose where=sets`, and `recheck` is not asked. A
  budget of 0 over R rows in more than R sets was once taken for "equal to a
  bound of 0"; with no relaxation exactly R patterns are true, so one set has
  none, and "one pattern of every set is true" is false. Never store the
  bound with a floor of 0. **`status=check-failed` means that the reading
  claimed a fact that `recheck` does not find in the formula (`where=` names
  the fact), or that the two runs of `emit` disagree: a fault of the pass,
  never a statement about the formula. Nothing is derived and the run goes on
  without the pass. A `check-failed` on any formula is a bug to find before
  anything else is measured; do not make `recheck` accept more.**
  (5) *The proof.* `tools/relax_toy_proof.py` is the reference: a new or
  changed line is written there first and checked by VeriPB (`selftest`),
  then ported; `tools/relax_pass_check.py` then runs the pass beside the
  reference on its toys (status, numbers, the clauses handed over, VeriPB on
  the stage's stream). `emit` runs twice: a counting run with no writer, which
  pays its own work, and the second run, which writes and lists the clauses
  for the search.
  The two have to agree in lines, terms, longest line, scans
  and clauses, or the pass ends as `check-failed` and marks the writer as
  failed. The second run is paid before its first line (`WRITE` units a term,
  and the scans), so that a limit cannot leave half a proof; it looks at the
  stop flag every `STEP` units (`Clock::poll`). Work that both runs do and
  that is no line's own goes through `Out::scan`. (6) *Work and memory.* One
  `Clock`; `pay` before the work; every table through `table`, `table_of` or
  `grow`, which ask the memory guard; the line buffer of the proof is asked
  for and made at its exact size before the second run.
  So is the list of clauses for the search. **The clauses for the search cost
  memory after the pass is over, in lists that do not ask (the stage's list,
  the solver's watch lists and clause store), and their number can be the
  square of a row's length: the pass asks for all of it (`HAND_CLAUSE` a
  clause, `HAND_LITERAL` a literal) before the first line, and nothing may be
  put into `derived.clauses` by an allocation that cannot be refused** (the
  sweep `long-rows` of `tests/structrelax.rs` under real limits a megabyte
  apart).
  (7) *Variables of its own.* The pattern variables,
  two a row, come first after `derived.last_var`, then the counters of the
  budget's nodes. Only pattern variables appear in clauses handed over (with
  `structrelaxtight=2`); the model printed covers the file's variables only.
  (8) *After a change to what the reading takes*: `tools/relax_pass_check.py`,
  the sixteen `Break` formulas, and the census of the three tracks before any
  timing run. *After a change to the proof*: the reference first, then
  `tools/relax_pass_check.py`, then the five refutable and the four tight
  `Break` formulas through the gate.
  (9) *If the pass is ever turned on by
  default*: `--structrelax=0` goes into every stock option list and every
  helper solver's list, and the tests of other steps on small formulas are
  read again (the pass answers before the search).
- **The double-counting pass (`src/structdouble.rs`; `structdouble`,
  `structdoubleticks`, `structdoubleclauses`, `structdoublemiss` (off);
  on by default since 2026-12-26,
  bead `SAT-playground-d96.123.10`; built in bead
  `SAT-playground-d96.123.1`; README, "The double-counting pass").** BINDING
  for any edit of the pass and of its paths in `src/structure.rs`. (1) *Where
  it runs.* Last in the stage, behind every other pass, the free-choice
  reading and walk and the input enumeration's reading, so that no reader of
  the stage sees its clauses; skipped where an earlier step refuted the
  formula or built a model; off where the stage cannot write its proof file
  (the proof on stdout, a file that cannot be made). Past `structclauses`, up
  to its own `structdoubleclauses`, it runs alone on the buffer after the
  free-choice reading, with the stage's two files of its own (`large_double`),
  and the other passes stay off. Its clause limit holds on both paths. A work
  limit of its own (`structdoubleticks`, counted from where the stage stands)
  and a guard of its own (`room::pass`). It prints one line `c structdouble
  status=...` on every path whenever the option is on (buffer overflow, no
  room, no proof file, a model built, refuted before, its own limit). The
  incremental test mode turns it off (`assume::inccnf_options`). **Where the
  stage is on for this pass alone, a run in which the pass steps aside or
  hands nothing has to be the run with the stage off**, and one reader of the
  input is left then, the control split: the buffer becomes its copy at the
  stage's end (`control::keep`), past the clause limit (`release_behind`, with
  the pass's clauses first) and at the end of the branch without the stage's
  proof file (`enabled_without_tensor_or_double`). **Past `structclauses` the
  buffer goes to the solver piece by piece after the pass (`release_behind`)
  whenever no reading follows**: held whole beside the solver's copy, a run
  that lived under a limit without the pass died with it after the pass had
  stepped aside for lack of memory (review round 1;
  `past_the_stage_s_clause_limit_the_input_is_never_held_twice`).
  (2) *What it may do to the run.* Two things and no other: for every wide
  component with a free indicator and at most `MAX_TOTALIZER_INPUTS` parts,
  hand over the clauses of the tool's `--write` (the indicators' definitions,
  the totalizer in both directions, its two units), over fresh variables after
  `derived.last_var`; and where the fixed indicators break the identity, the
  empty clause. Both only after every line of the proof reached the file and
  the counting run and the writing run agreed, all together or nothing. In
  every other case nothing is derived and nothing is written, and the search
  is the one without the pass with the work clock higher by the line's
  `ticks=` exactly.
  (3) *What its soundness rests on.* With a proof file: the stage's VeriPB
  proof, every clause handed over derived line by line (exclusions `rup`,
  at-most-one constraints `pol`, definitions `red`, the identity by sums,
  totalizer outputs by `red` and clauses by `pol` and again by `rup`, units by
  `pol`), checked by the gate. Without one, on the reading's own construction
  alone: an exclusion is a path in the binary implication graph at the root,
  so it follows from the clauses and the root units; step 7 checks every part
  again to be a clique of exclusions; E is the literals in exactly one part of
  each side. **A change to any of these is run with a proof file through the
  gate on the toys and on the twenty weighing formulas (the stage's stream
  through VeriPB) before a run without one is believed.**
  `log/weighgeneral-2026-12-24/identity_toy_proof.py` is the reference for the
  route; a new or changed line is checked there first.
  (4) *Reading by meaning.* No choice depends on literal numbers, signs or the
  order of clauses and literals: every set the method forms is defined by the
  formula, and a class of candidates that cannot be told apart and conflict is
  left out whole. The reading is the tool's (`tools/two-splits`, round 2) step
  for step with the tool's defaults, and the dump hook
  (`SAT_STRUCTDOUBLE_DUMP`) writes it in the tool's text form.
  (5) *Work.* Two counts: the tool's units, counted exactly as the tool counts
  them (`Prop::charge`) against the tool's limit, so that the limit cuts the
  formulas the tool cuts; and the pass's `Clock`, which every piece of work is
  paid on before it is done (also loading, the first pass, propagation and the
  proof), at `UNITS_PER_TICK` (8) units a tick, a piece the limit does not
  cover refused whole (`status=limit where=ticks`), the stop flag read every
  `STEP` units. The proof's writing run is paid before its first line (`WRITE`
  units a term); the counting run pays the same with a file and without one. A
  limit sweep in the tests allows a cut at exactly `work=` ticks. Every map of
  the pass uses a fixed hasher (`Map`'s own, or `Fixed`, the standard hasher
  with fixed keys; bead `SAT-playground-d96.123.11`): with the standard random
  seed the order in which a map is visited changes from run to run, and where
  that order decides when another table grows, the work count moved by a few
  units (`the_same_formula_costs_the_same_in_every_run`). **A new map of the
  pass takes `Fixed`.**
  With `structdoublemiss` above 0 (bead `SAT-playground-d96.123.7`, off by
  default) the clock also pays the misses of a model of the cache (`Cache`, a
  direct-mapped cache by table and entry, never by address, one set in 32
  kept), on the clock alone: the tool's units and its budget never see them,
  so the limit of the tool cuts the same formulas with the model and without
  it. Each miss is paid before the access it stands for: the model sees the
  access (a clause's counts by literal, the value and the mark of a literal
  in a list walked, the start and first line of a reached literal's list),
  the miss is paid, and only then is the access made, entry by entry
  (`walk_modelled`); the index of a touch comes from a table the model does
  not see or from an access already paid for. A charge the limit does not
  cover ends the pass before that access (review rounds 1 and 2: paid after
  a clause or a generation, and then a first walk that read the values
  before paying for them). At 0 nothing is touched or paid, and probing runs
  `probe_big::<false>`.
  **A new table that loading or probing reads entry by entry gets a touch in
  the model, or the fit is measured again** (`log/charge-2026-12-26`,
  `fit4.py` and `miss/read.py`).
  (6) *Memory.* Every table through `made`, `filled` or `grow`, which ask the
  memory guard; a list that grows with what the pass finds through
  `room::try_make_room`; the clauses for the search asked for (`HAND_CLAUSE` a
  clause, `HAND_LITERAL` a literal) before the first line; a refusal ends
  every loop at once and the pass with nothing handed over. Tests under real
  address-space limits a megabyte apart, in the stage and past it, and under
  limits the solver is told of (`a_table_that_finds_no_room_ends_the_pass`:
  refusals at loading, probing, the splits and the selection).
  (7) *Variables of its own.* The indicators, then the totalizer's outputs,
  after `derived.last_var`; the model printed covers the input's variables
  only.
  (8) *After a change to what the reading takes*:
  `log/double-2026-12-25/held/held.py` against the tool on the three tracks
  (the same status on every formula both finish and the dumps byte for byte)
  and `renamed/renamed.py` on the 33 formulas, before any timing run; a
  difference is explained or fixed in both. *After a change to the hand-over
  or the proof*: `tests/structdouble.rs` and the stage's stream of the twenty
  weighing formulas through VeriPB.
  (9) *On by default since 2026-12-26.* `--structdouble=0` is in every stock
  option list and `("structdouble", 0)` in every helper solver's list
  (`control`, `structdiv`, `structarith`, `structsort`, `structplanes`,
  `structparts`, `cardcover`, `structtensor`). The stage runs only on a
  formula the parser reads (`structure::prepare` and `structure::run`, from
  `application.rs`); a helper is fed through `internal::add` and never runs
  it, so the 0 there changes nothing today and keeps those lists complete, as
  for every pass of the stage. **A new stock list names it 0, and so does a
  new helper solver.** The pass's own tests give the 0 by name unless a test
  turns the pass on, and `the_pass_is_on_by_default` runs the binary with no
  option. The tests of other steps on small formulas were read again with a
  log of every refutation and every hand-over of the pass over the whole
  suite (the pass hands clauses before the search on toys of rows and
  columns); after a change to what the reading takes, read that log again
  (`log/doubleon-2026-12-26/answers_read.py`). The large path's memory was
  measured with the reading on in the full run (bead
  `SAT-playground-d96.123.8`: the same peak in the middle, up to 610 MiB
  more on formulas of 10 to 50 million clauses).
- **The cutting-planes engine (`src/cuts.rs`, `cuts`, off by default) and
  the cutting-planes pass (`src/structplanes.rs`, `structplanes`, on by
  default since 2026-12-11, and the stock option lists give
  `--structplanes=0`; epic `SAT-playground-d96.31`, the flip bead
  `d96.31.15`).** A test of the pass that means "off" has to give the 0 by
  name (`tests/structplanes.rs` goes through `STOCK_PATH`, which names it;
  `the_pass_is_on_by_default` runs the binary with no option). The helper
  solvers of the other passes and of the control split name the pass 0,
  and the incremental test mode turns it off. The engine holds cardinality
  constraints ("at least k of these literals"), each watching k + 1 of its
  literals, gives conflict analysis a clause for a literal it assigned, and
  at a conflict a constraint took part in runs a second analysis by
  generalized resolution whose result, when k >= 2, joins its store.
  (1) *Soundness rests on one fact*: every constraint held is implied by the
  formula, and the analysis only adds with positive multipliers, weakens by a
  literal's bound, saturates, and divides with rounding. Which reason is
  picked, and whether it had slack zero, decides usefulness only. Keep it
  so: nothing may enter the store that is not such a sum. (2) *The clause
  of an engine propagation* holds only the constraint's false literals that
  stand before the propagated literal on the trail. After a backtrack that
  kept the literal, another literal of the constraint can come back false on
  a higher level; taken into the reason it breaks kissat's shrinking (a
  reason literal above the propagated literal's level). (3) The flag `CUTS`
  on an assignment record is set together with `GAUSS`: every reader that
  skips a row of the XOR engine as a reason skips a constraint too, and
  `gauss::materialize_reason` hands a `CUTS` reason on. (4) A constraint
  that is added while literals are assigned puts its false literals that
  were assigned last among the watched ones; the kept literals of a
  backtrack are read again (`backtracked`). (5) *No proof in the main
  search*: a learned constraint depends on learned clauses, which the
  VeriPB stream does not hold, so with a proof the engine attaches only
  with a log (a helper of the pass). (6) *In a helper* (`cuts::give`, the
  log on) the constraints are never rewritten: their proof ids are those of
  the constraints as given. **A literal of a constraint is named in the log
  by the constraint's own stored external literal (`State::ext`), never
  through the solver's export table**: when the helper renumbers its
  variables (compaction, at a clause-database reduction) every variable
  fixed at the root becomes one internal variable, and the table then names
  the first of them for all. The proof weakened the wrong variable and
  VeriPB rejected it (review round 6; `php18-mixed-15percent-blocked` with
  263 unit clauses on fresh variables in front, a test). A clause's literal
  is named through the table: a clause holds no fixed literal after a
  renumbering. The helper runs with no inprocessing and no
  variable addition, so every line of its captured proof is a clause that
  unit propagation gives to a checker that propagates the constraints too.
  (7) *The pass* loads the structure pass's formula into the helper and has
  to skip the tautology slots (an empty slot loaded as it stands is the
  empty clause: found on `gm24sparrc`, where VeriPB rejected the proof). Its
  proof: the recovered constraints first, by the readers' own proofs; then
  the helper's lines as `rup`, each learned constraint's `pol` line at its
  place (`Entry::at`), its clauses restated by `rup` and deleted after, an
  `e` line that pins the result. A refutation whose proof cannot be written
  is no refutation. (8) *One work limit for the whole pass*
  (`structplanesticks`, 30M): loading the formula is charged only when the
  limit covers it together with the check of a model (reading it out and
  testing every clause: set aside before the helper is loaded, so that a
  model that is found can be checked), the helper's search gets three
  quarters of what is left, and the cost of the proof (every replayed line, every restated clause) is
  worked out before a line is written; when the rest does not cover it the
  pass declines (`status=no-budget-for-proof`) and the search goes on.
  `php18-mixed-15percent-blocked` needs 11.5M for the search and 0.8M for
  the proof: a smaller share for the helper loses it. The readers list a
  constraint once for every grid it stands in (200,000 entries for 80
  constraints on a formula of 480 variables), so the entries are told apart
  first by a fingerprint, a step a literal paid before it is done, and only
  the constraints that are kept are copied and paid with the loading.
  **One analysis of the engine has what is left of the run's work limit and
  no more** (`analyse`, `allow`): the search looks at its limit between
  conflicts only, an analysis on a large formula costs up to millions of
  units, and after conflicts in a row a helper was at 125M under a limit of
  30M (40 formulas of the three tracks; found by reading the pass's own work
  in its census, which no test had seen; the test is
  `one_analysis_of_the_engine_cannot_carry_the_pass_past_its_limit`). A
  constraint contradicted by root assignments alone is reported after a
  backtrack to the root, where the caller marks the solver inconsistent
  (review round 9: the solver's analysis asserts level zero).
  **Every hook of the engine that the solver calls ends with `charge`, on
  every one of its exits** (a hook with several exits is a wrapper around
  its body: `conflict` and `analyse`, `learned` and `join`, `build` and
  `attach`), and the report line's `pending` field says what is counted and
  not on the clock at the exit: the tests and `tools/cuts_fuzz.py` fail on anything but
  0 (review round 7: three exits of the analysis left work pending). (9) *Memory*: every table of the engine is asked of
  `room` before it grows (`has_room`, `try_make_room`). Refused in the main
  search, the engine stops for the run (`stop`: its lazy reasons are made
  into clauses first, then every table is freed); refused in a helper, it
  keeps what it has and learns no more (`full`). The set of constraints
  seen gets a constraint only when the constraint is kept, or it grows with
  everything that was turned down. (10) A constraint that asks for more
  literals than it has (a contradiction at the root) has no "length minus
  need": every such difference is a saturating one. (11) After any change:
  `cargo test --test cuts --test structplanes` (both hold sweeps under real
  address-space limits and under work limits), `python3
  tools/cuts_fuzz.py 600`, `tools/cuts_fuzz_gate.py 250` (every refutation
  through the gate), and `tools/cuts_variants.py 12`: renamed and
  shuffled copies of `php18-mixed-15percent-blocked` and
  `sgen1-unsat-121-100` with unit clauses on fresh variables put in, each
  with `--structplanes=1` through `tools/proof_gate.py`. **The random
  formulas of the fuzzers are refuted in a few conflicts and never reach a
  clause-database reduction, so they cannot see a fault that needs one**:
  on the build with the naming fault of (6) both fuzzers were clean and 4
  of 11 refuted variants had a proof VeriPB rejects.
- **The parts pass (`src/structparts.rs`, `structparts`, on by default since
  2026-12-20; beads `SAT-playground-dhs.1`, `dhs.5`; README, "The parts
  pass").** One recovered
  cardinality constraint ("at least `need` of these literals") over literals
  whose other clauses fall into two or more parts that share no variable; a
  helper solver is asked about each part alone how many of its counted
  literals can be true at most. (1) *Its place*: in the readers' block of
  the stage, behind the cutting-planes pass, with a limit of its own taken
  when it starts (`structpartsticks`) and a guard of its own; skipped when
  an earlier pass refuted the formula or built a model; its line `c
  structparts status=...` whenever the option is on. (2) *What it may do to
  the run*: hand over the empty clause, after every line of the proof was
  written and the writer was flushed; or hand over a model through
  `solver.freewalk.model`, after the model satisfied every clause of the
  input. Nothing else: in every other case the search is the one without
  the pass, with `ticks` and `work` higher by `readers + read_again +
  ticks` of its line, exactly. (`readers` is the count reader's own work,
  and is on the line only where the pass is the reader's only user: no
  count engine, no cutting-planes engine or pass. The grid reader does not
  run there.) (3) *Soundness does not depend on the split.* A part's
  clauses are clauses of the formula, the counter's clauses define fresh
  variables, and every counted literal is in exactly one part or in the
  free list; so the parts' bounds and the free literals add up to a bound
  on the constraint's sum, however the parts were chosen. Keep it so: a
  change to `split` (which blocks are left out, the n * n rule) can only
  change whether the numbers are small enough; a change that lets a
  counted literal fall out of the parts and the free list, or into two
  parts, makes a refutation wrong. Without a proof file the helper's word
  is the answer, so this is not something the checker would catch. (4)
  *A block is left out only when it has at most n * n variables* for n
  counted literals, *and no part may hold more than half of the formula's
  clauses*. Without the first rule a block that is most of the formula was
  left out wherever it reached every counted variable (30 timetable
  formulas: all but 268 to 436 of the clauses), the "parts" were those few
  hundred clauses, and the last helper run was a plain search over the
  whole formula with the parts' variables fixed: up to 74.5 s for nothing,
  or a model because the fixed values happened to fit. Without the second,
  a first question to a part that was 81% to 99% of the formula ran into
  its limit after 32 to 40 s (five formulas). That last run is also cut at
  `WHOLE_CONFLICTS`. (5) *The helper
  runs with no inprocessing* and no other pass or engine, so that every
  line of its captured proof is a clause unit propagation gives; a part is
  loaded in its own variable numbers (1..p, the counter's variables after
  them), and the lines are renamed for the proof. (6) *The counter and its
  proof are one thing in two places*: `Counter::clauses` (C1 to C4) and
  `write_bound` (D1, D2, the `pol` line of each clause, the `pbc` of the
  unit, the bound). `tools/parts_toy_proof.py` is the checked reference
  for both and for the split: a change goes into the tool too, and its
  `selftest` has to pass (every toy through VeriPB, a false bound
  rejected). (7) *The second reading*: where the count reader's own limit
  cut its reading short (`Reading::finished` false) the stage reads once
  more for this pass alone, under `structpartsreadticks`; the engines keep
  the first reading untouched. It is made whenever the first is unfinished,
  also where the first already holds what the pass needs (`1-ET-512-K-96`
  and `K-102`, which are answered with `structpartsreadticks=0` too;
  `K-110` and `K-120` are not): trying the first reading first would need a second
  attempt wherever that fails. (8) *Work*: every scan and table is charged
  before it is made, a part's question gets three quarters of what is left
  (the last run over the whole formula gets what is left after its model
  check, and at most `WHOLE_CONFLICTS` conflicts), a model check is set
  aside before a helper is loaded, and the proof is charged
  before its first line, with a proof file or without one, so the verdict
  and the work do not depend on a proof being asked for. The parts' bounds
  are counted term by term (`bound_cost`); the constraint's own proof is
  charged at the reader's plan (`Reading::terms`), as the count engine and
  the cutting-planes pass charge it. **That plan is an upper bound, about
  9 times what a decision diagram's proof writes and several hundred times
  an adder network's**, so a constraint over thousands of literals written
  with adders can end as `no-budget-for-proof` after every question was
  answered, and on the three 512-vertex refutations of the tracks 58% of
  the pass's own work is that charge (bead `SAT-playground-dhs.3`: an
  exact count before writing, for all three users). The proof of a part's bound is about J x m x m terms for m
  counted literals and bound J - 1, since every counter variable's
  definition names a prefix of the literals (a part of 1,526 literals with
  bound 59: a file of 1.1 GB, which VeriPB checked in 34 minutes with 11
  GB in the reviewing agent's run; bead `SAT-playground-dhs.4`). The stop
  flag is looked at before the proof of the parts' bounds is begun and
  while a part's bound is written (`write_bound`), not while the reader
  writes the constraint's own proof, nor while the few `rup` lines of a
  part without a model are written (each is complete, and the writer is
  flushed before the empty clause is handed over) (in the same agent's runs a stop then took effect 0.3 to 2.3 s late
  on `1-ET-512-K-102`); a stop inside a `pbc` block marks the writer as
  failed, because the block is left open, and a stop outside one does not.
  (9) *Memory*: `room::ask`
  before every table whose size comes from the formula or from a part,
  `room::helper` before every helper; no list grows past what was asked
  for: the counter's clauses are reserved at their exact size after the
  question (`add_counter`; review round 2b: they had grown to 32 MiB behind
  a question of 18), and the lists of the split and of the parts, which
  grow by doubling, are asked for at twice their final size; the helper's lines go into the proof one at a time
  (`Writer::pbc_begin`, `pbc_rup`, `pbc_end`) and the ids are deleted in
  pieces, so that neither is a buffer; a "no" ends the pass as `no-room`.
  After any change: `cargo test --bin
  sat-solver structparts`, `cargo test --test structparts` (once without
  `--release` too; it holds the sweep under work limits and the sweep
  under real memory limits a megabyte apart), `python3
  tools/parts_toy_proof.py selftest`, the five `1-ET` formulas of the hard
  set with `--structparts=1` (four proofs through `tools/proof_gate.py`,
  the model of `K-96` through `tools/verify_sat.py`;
  `log/parts-2026-12-19/targets.sh`), and `log/parts-2026-12-19/same.py`
  on a frozen build. That script was written while the pass was off by
  default: it compares no option with `--structparts=1`, which is now on
  with on and tests nothing. `log/splitcut-2026-12-21/same3.py` gives
  `--structparts=0` by name, and runs the build before beside the new one
  on the same formulas.
- **The split bound (`src/structparts.rs`: `cut_part`, `solve_cut`,
  `refute_cut`, `write_counter`, `Lifted`, `write_lifted`; option
  `structpartscut`, on by default since 2026-12-23; bead `SAT-playground-d96.48`; README,
  "The split bound").** Where every set of counted literals the parts pass
  tried ends in one part (or one that holds most of the formula), the part
  with the most clauses is cut along breadth-first layers and the clauses
  across the boundary are left out. (1) *Off means off*: with the option at
  0 no line of it runs and the pass's line has no `cut` field. (2) *Only
  after every set was tried without it*: where the pass answers today the
  option changes nothing (`not_shaped` holds the tried sets, without their
  splits, so that a later set's split asks for its room as without the
  option; the cut looks at them only after the loop and splits again,
  charged; a set whose split has no part with clauses has nothing to cut
  and is not kept). (3) *Soundness does not depend on the cut*:
  the parts after it are groups of clauses of the formula, and every counted
  literal is in exactly one part or free (point (3) of the parts pass); a
  layering, a boundary or a balance rule can only change whether the bounds
  are small enough. Keep that: a change that drops a counted literal from
  the parts and from the free list, or puts it in two parts, makes a
  refutation wrong. (4) *What it may do to the run*: refute only. Without a
  proof file the helper's word is the answer (`derived.add(&[], 0)`). With
  one, the proof is in two files. The stage's VeriPB file gets the
  constraint's own proof, every bounded part's counter (`red` D1, D2 and its
  clauses C1..C4 by `pol`) and the clause "one of the parts reaches its
  threshold" (`rup` from the sum constraint + D2(m,J) of every bounded part +
  a weakening of every other literal); those clauses go into F' over fresh
  variables, and only when every line is written. The helper's proof, kept
  with its deletions (`init_captured_steps`), goes into the DRAT proof with
  -s(m,J) added to every line (`write_lifted`), as soon as the stage's files
  are complete and before the formula is loaded (`structure.rs`, at the end
  of the stage; a failed write of those files clears the lines), then the
  units -s(m,J), which the solver gets as clauses after the formula: with F'
  they leave the empty clause to the first propagation. F' gets no empty
  clause and the VeriPB file ends `output EQUISATISFIABLE FILE`. Why not the `pbc` blocks of separate parts: VeriPB
  checks about 1,100 `rup` lines a second on these proofs and slows as its
  database grows (1.4M lines of a 1-ZC half: no verdict in 2 hours in a
  block, 20 minutes at the top level with the deletions), drat-trim 121 s;
  at 3,600 s for the harness's checker a 6M-line half would not be
  confirmed. (5) *The lines' rules*: a helper line that holds s(m,J) is a
  tautology when lifted and is left out; one that holds -s(m,J) is written
  as it is; a deletion of a clause of the helper's input (`Lifted::input`,
  hashes of the part's clauses, the counter's and the unit) is left out, as
  drat-trim would warn that it names a clause it never had (one line of
  output a deletion), unless it holds -s(m,J) (a clause of F', whose
  lifted copy the helper added when it shrank it). drat-trim takes 603 s
  without the deletions and 121 s with them on the half above. The writing
  looks at the termination flag every 4,096 lines; told to stop, it ends
  and hands the solver only the units of the parts written whole (review
  round 2b; `the_drat_lines_stop_when_the_run_is_told_to`). (6) *The
  questions aim at a refutation* (`shares`, `ask_at`): need - 1 - free is
  shared out by the parts' counted literals, a share never below a part's
  best model or above its bound, and the part with the most room between
  its share and its best model is asked first; asking one more than the
  best model, as for separate parts, would end on the part's maximum plus
  one, the hardest question (on a 1-ZC half: no answer in 3,600 s, where the
  question one below it takes 64 s). The first version asked the first part
  whose share was below its bound: once a model had pinned a half's share
  at its best model, that half was asked one more each time, and on
  `1-ZC-512-K-60`, which has a model, it ran into the limit on "at least 32
  of 255" where a model of the other half ended it at once (`open`).
  (7) *Work*: the look is charged before it is made
  (`cut_cost`: the part's literals counted first, a step a clause, then
  three searches and two layerings in one piece, after a second split of
  the set), to the pass's limit; once a cut is taken the pass has the cut's
  own limit from there (`structpartscutticks`, 30G, never past the
  solver's: 1-ZC-512-K-67's harder question takes about 15G, and where the
  bound needs a question the helper does not answer, the limit is what the
  step costs), and the proof (the
  counters, every helper step, the input's hashes) is charged before its
  first line, with a proof file or without one. (8) *Memory*: the look's
  tables are asked for with the charge; the helper's proof is kept in
  memory with its deletions, as the pass's captured proofs are (on a 1-ZC
  half of the k = 33 question about 6M steps). After any change: `cargo
  test --bin sat-solver structparts`, `cargo test --test structparts` (the
  cut's tests are there, among them a sweep of the cut's limit and of real
  memory limits a megabyte apart; once without `--release`), `python3
  tools/parts_toy_proof.py selftest` (its cut toys run both files through
  the gate, and two false proofs must be rejected), the 1-ZC targets with
  the gate (`log/splitcut-2026-12-21/`), the same-search check of the
  option on and off on the formulas where a cut is looked at, and the
  parts pass's own checks (its entry above), since the cut is in its code.
- **An input literal counted in place of an equal literal of the encoding
  (`src/structparts.rs`: `equal_inputs`, `write_swaps`, `EquivLimit`;
  options `structpartsequiv`, off by default, and `structpartsequivticks`;
  bead `SAT-playground-d96.94`; README, "An input literal counted in place
  of an equal literal of the encoding").** The count reader can return a
  constraint that counts a literal l of the encoding's own where the
  formula has an input literal x equal to it (the 1-ZC files: `-x513`, the
  first state of the file's counter, for the vertex `x1`). The split then
  finds l in no kept clause, counts it as true and leaves x's clauses out
  with the encoding, which costs the bound one unit. With the option the
  split bound counts x in l's place. (1) *The reader is not changed.* Five
  steps that are on by default read what `cardread` returns (the count
  engine, counts as rows, the clique covers of the demand check, the
  cutting-planes pass, this pass): the exchange is made in this pass's own copy of the
  literals (`Group::lits`, the pairs in `Group::swaps`), never in
  `Reading::found`. (2) *Off means off, and only for the split bound*:
  with the option at 0 no line of it runs and the pass's line has no
  `equiv` field. With it on, the first loop over the sets is the loop
  without it (a set's free literals are kept with the set when they are at
  most `MAX_FREE`, 64: a list moved, not copied); the look is made in the
  second loop, on a set that was not the shape and goes to the cut, so
  where the pass answers today nothing is looked at, and with
  `structpartscut=0` the option does nothing. An exchange on a set with
  separate parts is not built (bead `SAT-playground-d96.112`; `refute`
  asserts that it gets no exchanged set). *An exchange that gives no cut
  is undone*: with x counted its own clauses are kept, and they can cross
  the boundary the set as read is cut along (a vertex next to every other:
  `refuted` without the option, no cut with the exchange). So the set with
  the literals exchanged gets its look for a cut first (`cut_look`), inside
  what is left of the option's own limit, and when no cut is taken there
  the exchange is undone (`equiv=back`; `equiv=cut-limit` when that look
  did not fit what was left of the option's limit) and the set as read gets
  its look, with the limit it has without the option. (3) *What an exchange rests on*:
  clauses of the formula alone. "l implies x" is the clause (-l v x) or two
  clauses (-l v y), (-y v x) with y not counted; when the constraint over
  the negated literals is used too (`both`), "x implies l" the same way.
  The constraint over the exchanged literals is the constraint as read
  plus one link for every exchange, and that is what the proof writes
  (`write_swaps`, called from `refute_cut` only): each link a `rup` line,
  one `pol` line that adds them to the reader's constraint, and an `e`
  line that checks the sum to be "at least need of the group's literals",
  the constraint every later line is written for. A change that lets
  `pick` take an x without the implication the direction needs makes a
  refutation wrong, and only a run with a proof file would show it:
  `tools/parts_toy_proof.py` has the three lines (`prove_swap`) and a toy
  of a false exchange that VeriPB has to reject. The link lines are not
  deleted (a deletion would have to come after the `pol` line, and they
  are two-literal clauses). (4) *The rule for x's own clause decides
  usefulness, never soundness*: x needs a clause whose other variables are
  all counted and lie in kept clauses, so that with x counted that clause
  is kept and x lies in a part. Each x is taken for one l. (5) *Work*:
  both scans are charged before they are made (`equiv_cost`,
  `equiv_again`; the second scan only when a linked literal has no x yet
  and it fits), against a limit of the option's own
  (`structpartsequivticks`, 400,000K for the whole pass, never past the
  solver's; with 100,000K the exchange on the two 1-ZC-1024 files, 6.6M
  clauses, was found and then undone: the scans take 41M ticks there), which also holds the look for a cut on an exchanged set when
  that look ends without a cut; the pass's limit is moved by what the
  option charged, so that everything after it has what it has without the
  option: where no literal stays exchanged (`equiv` is `none`, `many`,
  `limit`, `back` or `cut-limit`) the pass's line is the line without the option with
  `ticks` higher by `equiv_ticks` exactly, and so is the run's work clock. The
  three proof lines are charged in `refute_cut` (`swaps_cost`), with a
  proof file or without one. (6) *Memory*: two bytes a variable and the
  links of the free literals, asked of `room` before the look; a "no" ends
  the pass (`no-room where=equiv`), as any "no" does. A set with more than
  `MAX_FREE` free literals is not looked at (`equiv=many`, no work), and a
  literal keeps at most `MAX_LINKS` (8) implications of each kind, the
  first in the order of the clauses, and the second scan takes up at most
  `MAX_HITS` (4,096) clauses: fixed sizes, so nothing here grows with what
  is found. (7) *A cut taken on the exchanged set is the pass's answer*:
  when its questions run into the cut's limit, the set as read is not
  tried again, and the pass can spend more than it does without the
  option (`1-ZC-512-K-64`: the exchanged set's first bound question is
  answered and a second is asked, 27.9G ticks in place of 22.5G, and
  nothing comes of it). So "where nothing stays exchanged the work is
  higher by `equiv_ticks`" says nothing about the formulas with an
  exchange: those are measured on the clock, old against new, and
  `1-ZC-512-K-65` falls only with the cut's limit raised too (the two
  questions take 40.8G ticks; the limit as shipped is 30G). After any
  change: the checks of the parts pass and of the
  split bound (the two entries above), `python3 tools/parts_toy_proof.py
  selftest`, `1-ZC-512-K-65` with `--structpartsequiv=1
  --structpartscutticks=60000000` and `K-67` with `--structpartsequiv=1`
  through the gate, and `census.py` and `same.py` of
  `log/zcread-2026-12-23/` on a frozen build (the census with the option
  on, off, and on the build before with no word of the option:
  `cmp_arms.py`).
- **Input enumeration (`src/structenum.rs`, `structenum`, on by default
  since 2026-12-11, and the stock option lists give `--structenum=0`; beads
  `SAT-playground-d96.31.6` and `d96.31.15`).** With the cutting-planes
  pass on too, a model the pass's helper solver finds comes first and the
  enumeration is then not planned: a test of the enumeration under the
  binary's defaults gives `--structplanes=0`
  (`tests/structenum.rs`, `the_step_is_on_by_default`). A formula that is a circuit of small
  gates with at most `structenumbits` free inputs is answered by trying
  every input value, 512 at a step. (1) *Models only, each checked*: a
  surviving value is expanded and checked against every clause of the input
  (`freewalk::satisfies`) before it is answered, so a gate read wrongly costs
  time and nothing else; when no value survives the step says nothing. (2)
  Gates are read by meaning (a variable is determined in a group of clauses
  over at most six variables when no combination of the others allows both
  of its values), clauses are found by looking variable sets up, never by
  scanning occurrence lists (that reader ran into its limit on every large
  formula), and a group keeps no list of its clauses (those lists outgrew
  the formula). A table over one variable is a copy, a negation or a
  constant: a constant read as a negation was a bug of the first version.
  (3) The reading is in the structure pass under `structenumreadticks`
  (20M), behind a look at a sample of the variables (`screen`) that turns
  down a formula that is no circuit (1.4M ticks in the middle of the 539
  such formulas of the three tracks; the lookup by variable set is built
  from the whole formula first). It pays
  before it does (`Meter::pay`, which also reads the termination flag), and
  its work goes straight onto the solver's clock, so a run ended inside it
  reports it. (4) The enumeration is a turn of the search loop, once, when
  the search has done `structenumdelay` per cent of the work the enumeration
  is estimated to cost, under `structenumticks`; its word operations count
  as ticks (`OPS_PER_TICK`), the table of values is paid before it is made,
  a batch before it is evaluated (`batch_ops`, checks included), a surviving
  value before it is read out and checked (a step for every variable and
  every literal of the input), and the work is published every 64 batches. (5) The evaluation loop has a
  twin compiled for AVX2 and picked at run time; the solver as a whole stays
  generic x86-64. (6) The tables are asked of `room` before they are made,
  the reading's before the look and before the reading.
- **Gates over more than six variables in the input enumeration
  (`src/structenum.rs`: `look`, `Wide::touch`, `eval_wide`; option
  `structenumwide`, on by default since 2026-12-14; bead `SAT-playground-d96.31.8`).** A
  gate with several outputs written as a relation is, over its k variables,
  one clause of k literals for every value combination that is no row of
  its table. (1) *Off means off*: with the option at 0, or the enumeration
  off, no line of the look and no work. (2) *The look comes first and has
  the reading's limit* (`structenumreadticks`). When it keeps no group the
  stage takes the reading's limit again, so that the reading is the one
  without the option, to the tick, and the run is that run with the look's
  work on the clock; when it keeps a group, the look and the reading share
  the one limit. Keep that split: a look that used up the reading's limit
  where it found nothing would change which formulas get a plan. (3) *What
  is kept*: a group of at least 2^(k-1) different clauses over one set of k
  variables, 7 <= k <= 16, in which some variable is determined by the
  others. The groups are found by a hash of the variable set; a clause
  whose set differs from the group's (two sets with one hash) is left out
  of the relation and stays an ordinary clause (`odd`), so a relation never
  forbids more than its clauses do. The slot table is at most a megabyte
  (with slots for twice the clauses a formula of three million clauses of
  eight literals took 166 ns a clause, most of it waiting for memory). Every
  pass is paid in one piece before it is made. (4) *In the cut* a constant
  among a group's variables removes the rows that disagree; a variable on
  which the rows that are left agree is a constant too; and the group fires
  when no such variable is waiting and its rows differ pairwise on its
  known variables. **At a fire a variable is computed only when it is known
  nowhere, by the cut's own table and not by the group's masks**: a
  variable that is known and has not come to the group yet is still on the
  stack, and learned a second time it would be counted off twice in the
  groups of at most six variables. Such a variable is compared with the
  row's value instead. A group whose constants leave it no row ends the plan
  (`no-rows`): the formula has no model, and the step says nothing. (5)
  *Cost*: `wide_cost` is what `eval_body` adds for the operation; the two
  have to stay one number, because a batch is evaluated only when the
  allowance covers `batch_ops`. (6) Models only, each checked, as for the
  step: a relation read wrongly costs time and nothing else. (7) The memory
  question of the reading counts a clause of a kept group at its place in
  the copy of the input, not at the 512 bytes of a clause that is filed
  under its variable set. After any change: `cargo test --bin sat-solver
  structenum`, `cargo test --test structenumwide` (once without `--release`
  too), the seventeen `circuit_` formulas of the 2024 and 2025 tracks with
  `--structenumwide=1 --structenumdelay=0`, each model through
  `tools/verify_sat.py`, and `log/readers-2026-12-11/same.py` on a frozen
  build. `tools/wide-gates` is the census tool the reading was measured
  with before it was built; its look is the solver's, its cut is an
  estimate (it has no rule for agreeing rows).
- **Parity constraints with a subsumed clause (`src/structparity.rs`:
  `subsumed`; option `gausssubsumed`, on by default since 2026-12-14; bead
  `SAT-playground-d96.31.9`).** `x xor y xor z = 0` is four clauses; with
  `(x y -z)` missing and `(x y)` in the formula the constraint still holds.
  (1) *For the parity engine's reading only* (`xors`). The parity pass
  (`closed_systems`) reads the constraints as the formula writes them: a
  system is closed when its variables occur in its own clauses only, and the
  shorter clause is a clause outside them; and the flip of a cycle has to
  map every clause onto a clause. (2) *It never takes a constraint away.*
  It runs after the reading as it was, in the same order and with the same
  work, and spends only what the stage's base limit leaves after the scan
  that follows it (a unit a literal and a clause at the most, `reserve`): a
  piece that the rest does not cover ends this part and keeps what was read.
  Without that, a reading that fits its limit without the option could run
  past it with the option, and the engine would get nothing. (3) *What is
  read*: a group over k >= 3 variables that is no constraint, holds at
  least half of the 2^(k-1) clauses of one parity, and has a shorter clause
  of the formula (a unit clause, or a clause filed under a subset of the
  variable set) inside each missing one. The shorter clauses are looked up
  in the reading's own table of the groups; this part makes no table but
  the sorted list of the unit clauses, which grows through `room`. A
  formula without a candidate pays for a walk over its groups. (4) *The
  constraint's clause list is the clauses that are there.* The shorter
  clause stays a clause outside the constraints, so its variables count as
  mixed and are no helpers of the engine. (5) *No line of a proof is
  written here.* The engine's proof derives a constraint's parity from the
  formula by unit propagation (`gaussproof::base_of`, the `rup` lines), and
  a shorter clause is falsified wherever the clause it subsumes would be.
  **If that derivation is ever changed to name the constraint's clauses by
  their ids, this reading has to hand over the ids of the shorter clauses.**
  After any change: `cargo test --bin sat-solver structparity`, `cargo test
  --test gausssubsumed` (two refutations through the gate, at the build of
  the matrix and in the search; once without `--release` too),
  `two-trees-511v` of the 2024 track with `--gausssubsumed=1` (76
  constraints read, a model with no conflict), and
  `log/readers-2026-12-11/same.py` on a frozen build.
- **The symmetry pass's lex-leader mode (`src/structsym.rs`: `Lex`, `lex_point`,
  `chain_of`, `proof_block_bytes`; options `structsymlex`, off by default, and
  `structsymlexvars`; bead `SAT-playground-d96.31.10`).** A lex-leader chain for two
  interchangeable rows says that the assignment, read in a fixed order of the variables, is
  not larger than its copy with the two rows exchanged; it is written as clauses with helper
  variables ("equal so far") and proved by VeriPB's dominance rule, as the point step's chains
  are. (1) *Off means off*: with the option at 0 the pass is the pass as it was, with no line
  and no work. (2) *Unit fixings first*: the mode takes over at its point, where the next
  fixing would derive a clause of two or more literals or nothing transports while matrices
  are left. It is tried once. When it writes chains the pass ends, because a later fixing's
  redundance step would have to map the chains and an exchange of rows does not. Where it
  writes nothing (`declined`, `limit`, `no-room`) the pass goes on as without it: what the
  mode charged stays on the clock, and the pass's limits and the stage's base limit (tick
  counts to stop at; the XOR reading behind the pass has the stage's) move on by as much,
  never past the run's tick limit (`Lex::give_back`, and the stage after the pass; Codex
  review rounds 3 and 4: under a tight limit the pass had derived less, and the XOR reading
  had read nothing). So the search is the one without the mode and the work is higher by the
  mode's own, exactly (`a_declined_matrix_leaves_the_pass_as_it_was`,
  `the_xor_reading_keeps_its_allowance_after_a_decline`). (3) *Why the
  dominance step holds*: `load_order` moves every constraint derived so far into the core, and
  the dom step's witness, the whole exchange of two rows, has to map every core constraint
  onto one the checker can derive. Before the point the pass derives units only (and the
  parity pass before it units only), and an exchange maps a unit onto a unit (`swap_map` lets
  an assigned entry go only to an entry of the same value). **If the point is ever moved after
  a fixing of two or more literals, the exchange has to map that clause too.** (4) *One order
  for every matrix taken*: the matrix with the most rows first, each row-major (rows by the
  variable of their first entry, columns by the variable of the first row's entry, one column
  a variable), a variable placed once, at most `structsymlexvars` variables (4,096 at the
  most); a matrix in which a variable stands in two rows (`status=declined where=shared`),
  with no unassigned column (`where=assigned`) or with more rows than the cap leaves room for
  (`where=large`) is not taken (`where=` names the last matrix turned down). **Every chain is built from the
  order once it is final** (Codex review round 1): a later matrix may place variables an
  earlier one's exchanges move, and the dom step needs a term for every variable of the loaded
  order its witness moves, or the checker cannot close the step. The chains are the point
  step's (`structpoints::add_chains_as`, the order named `rowlex<n>`): the moved variables the
  order covers, in its order, up to the last whose image has not come before it, and the
  witness is the whole exchange. (5) *Work and memory*: the selection is reserved before it
  runs (16 a matrix entry), the chains with their proof as one piece
  (`structpoints::chain_cost`); the selection's tables and then the proof block's peak
  (`proof_block_bytes`: the powers of two, their negations, the order's definition line and
  the longest dom line while they grow by doubling, the chain clauses) are asked of `room`
  first (Codex review round 1: a large order with a proof had died where the run without the
  mode answered). A refusal ends the mode (`status=limit` or `no-room`) and the pass goes on:
  `room::ask` raises the stop flag of the guard it runs in, so each of the mode's questions
  runs in a guard of its own (`room::pass`), which lowers the flag again, and the mode starts
  only with the flag down (Codex review round 4: a "no" had ended the pass's fixing and the
  passes behind it; `a_question_the_mode_is_refused_ends_the_mode_alone`).
  (6) *Its line*, whenever the option is on and the stage ran its passes: `c structsymlex
  status=... fixings= matrices= rows= vars= chains= clauses= helpers= work=`, with `work` the
  ticks the mode itself charged; statuses `none` (the point was never reached), `added`,
  `declined where=...`, `limit`, `no-room`, and `skipped where=points|refuted-before|structsym-off`.
  (7) Without a proof file the powers of two and the coefficient maps are not built (they
  serve the proof lines alone), and the memory question does not count them; with one it
  does (Codex review round 2: without a proof they were built and not asked for). After any
  change: `cargo test --test structsymlex` (once without `--release` too; it holds the sweeps
  under real memory limits a megabyte apart, with a proof file and without one), and
  bphp_p23_h22 of the 2024 track with `--structsymlex=1` through `tools/proof_gate.py`.
- **A guess is allowed only where a verification follows it** (the
  pairing of entries refinement cannot tell apart, the rows a second
  anchor sorts). A guessed matrix that fails is retried once with the
  refinement before the guesses, never used unverified.

## The twin-block step (`src/twin.rs`, `factortwin`, on by default since 2026-12-23) — BINDING

Not in kissat (bead `SAT-playground-d96.49`; README, "Twin blocks written
with new variables"). A *short* clause has at most `factortwinsize` (3)
literals; the *remainders* of a literal are its short clauses with it taken
out; literals with the same remainders are *twins*; a class L of twins with
remainders R is the *block* of the |L| x |R| clauses (l | r), and the step
writes it with one new variable t as (t | l) for l in L and (-t | r) for r
in R, then deletes the block. It runs in rounds (a product block takes two)
while a class removes at least `factortwinmin` (16) clauses, and it writes
anything only when the screen's classes would remove at least
`factortwinshare` (100) per mille of the short clauses: a formula made of
blocks, not one with a few incidental ones (on the three tracks, with the
minimum of 16, the share is at least 0.142 on the 21 formulas it rewrites and
at most 0.088 on every other one). The report mode (`factortwin=2`) stops
before the share test, and with `factortwinmin=1` its estimate also counts
the small classes the default drops: a census in the report mode names more
formulas than the default rewrites (32 against 21 on the three tracks); the
step's own line in mode 1 is what decides.

- *Its place*: kissat's initial preprocessing, right before its own variable
  addition (`probe::probe_initially`), once a solver, and only with `factor`
  on, so never in the helper solvers of our passes and of the control split
  (they run with `factor` 0) and never under assumptions. It is not a pass
  of the structure stage: it deletes clauses, which the stage may not, and
  it runs on formulas past `structclauses`.
- *What it may do to the run*: where its screen finds no class worth a block,
  nothing but its own tables, kissat's `marks` (set and cleared within one
  watch list) and the work clock: the search is the one without it, with
  `ticks` and `work` higher by `work=` of its line, exactly
  (`log/twin-2026-12-21/census.py` checks this on the three tracks; the
  report mode, `factortwin=2`, never rewrites and is checked the same way).
  Where a class qualifies it enters kissat's dense mode, rewrites and resumes
  sparse mode; the search then changes, as with kissat's variable addition.
  A question about memory answered "no" before dense mode (`where=screen`,
  `classes`, `dense`) leaves the search as it was.
- *Soundness rests on `verify`*, made on the dense occurrence lists and not on
  the screen's hashes: every literal of a class has exactly the first
  literal's remainders, each once, so every clause (l | r) of the block is in
  the formula and the deleted clauses are resolvents of the new ones. Never
  weaken it: with one clause of a block missing the new clauses imply a
  clause the formula does not, and a formula with a model can lose it (the
  control `bad` of `log/twin-2026-12-21/toy/`, which drat-trim rejects). No
  class holds a literal over a variable that is assigned, inactive, frozen
  for assumptions or a column of the parity engine (`gauss.frozen`), nor a
  literal that shares a short clause with one: the step touches no clause
  over such a variable. A class with a literal and its negation is dropped.
- *The proof* is written by kissat's own calls (`new_binary_clause`,
  `new_irredundant_clause`, `delete_binary`, `mark_clause_as_garbage`), block
  by block: (t | l), then (-t | r) (the new variable first: the RAT pivot),
  then the block's deletions. In memory the old clauses leave the occurrence
  lists before the new ones come (`rewrite`), so that no list moves; the
  pushes of the new clauses are never dropped (a binary clause lives only in
  its watch lists). The new variables are kissat's extension variables
  (`import::fresh_literal`) and get kissat's treatment of the variables of
  its variable addition (`factor::adjust_fresh_variables`); the printed model
  is the input's variables only, and every model of the rewritten formula is
  one of the input.
- *The gate*: drat-trim's RAT check walks every clause it holds, so a
  refutation through the step takes it hours to days (`K4-L3`: 948,239
  definitions among 13.2 million clauses). `tools/twin_gate.py` runs the
  gate's VeriPB stage unchanged, then `tools/twin-check`, which moves the
  definitions of new variables into the formula when every resolvent of two
  of them is a clause of the formula or of an earlier accepted definition
  (its source says why that keeps the formula satisfiable), then drat-trim on
  the rest. Check a refutation through the step with it; `tools/proof_gate.py`
  stays right and is only slow. The harness does so by itself since 2026-12-23
  (`tools/feature_ablation.py`, `_check_refutation`): a run whose output has a
  `c factortwin` line with `blocks=` above 0 goes to `twin_gate.py`, every
  other one to `proof_gate.py`. The rule reads `blocks=`, not the status: a
  step that ends with `limit`, `no-room` or `stopped` after a round has
  written blocks. So keep that field on the line, and its meaning.
  `tools/smoke_test.sh` and `bench.sh` keep the plain gate. Moving can change the check of a line that
  stays (Codex review round 4): a RAT step on p is checked against every
  clause that holds -p, so the tool moves no definition with a literal m
  whose complement -m is the first literal of a line that stays before it
  (`kept=` on its line), and when drat-trim rejects the moved proof the gate
  checks the proof as written as `tools/proof_gate.py` does (`written=`). A
  change to the tool keeps both, and its self-test has a case for each.
- *Work*: one `Clock` (eight units a tick; a unit is a word read, a literal
  hashed, an entry written), paid before the work it pays for, a piece the
  limit (`factortwinticks`, thousands of ticks) does not cover refused whole,
  and under a work limit of the run (`SAT_LIMIT_TICKS`) the step's limit is
  at most what is left of it (Codex review round 3: the whole screen was paid
  past the run's limit); the ticks go on `statistics.ticks` only. kissat's own `factor_ticks` are not
  on the work clock, so neither the dense mode's connection nor kissat's
  collection afterwards is charged beyond the step's own scans.
- *Memory*: `room::enter` (`Step::Twin`) asks at once for everything the
  step holds before it changes the solver: the screen's tables (13.5 bytes a
  literal), the classes (44 bytes a literal) and the dense mode's occurrence
  lists (`bytes_of_lists`). A "no" there comes before the step holds any
  memory, and the search is the one without it. As first built, the lists
  were asked for after the screen; a "no" there came once the screen had
  held its tables and given them back, and that changed a later answer of
  the guard (the debug build, at a told limit of 14 MB: a toy's search
  differed, `tests/factortwin.rs`, told limits). So never ask between the
  screen and dense mode, and give a later round's question its tables and
  classes together. After that: `room::ask` before each round's rewrite,
  `arena::try_room` before the new clauses, `try_make_room` for the
  verification's table; the dense lists are connected with pushes that may
  be dropped, and a drop ends the step before anything is rewritten
  (`where=connect`).
- *Its line*, whenever the step runs and the solver is not quiet: `c
  factortwin status=... size= read= candidates= estimate= largest= rounds=
  blocks= removed= added= work= ms=`, with `work` the ticks it put on the
  clock (exactly) and `ms` its wall time. Statuses: `none` (no class worth
  a block; `where=share` when the classes are below the share), `report`
  (the report mode found some; it ignores the share), `rewritten`, `declined
  where=verify` (no class held on the lists: not expected), `limit`,
  `no-room` and `stopped` with `where=` the part (`screen`, `classes`,
  `connect`, `verify`, `rewrite`; `no-room where=screen` with `rounds=0` is
  the first question, the only refusal before the solver changes), and `skipped
  where=inconsistent|assumptions`.
- After any change: `cargo test --bin sat-solver twin`, `cargo test --test
  factortwin` (once without `--release`; it holds the sweeps under real
  limits and under told limits, `--memlimit`, a megabyte apart), `python3
  tools/twin_gate.py selftest`, the five `reg-n` targets with
  `--factortwin=1` at three seeds through `tools/twin_gate.py`
  (`log/twin-2026-12-21/seeds.py`), and `log/twin-2026-12-21/census.py` on a
  frozen build.

## The swap moves of the free-choice walk (`src/freewalk.rs`: `read_tables`, `read_classes`, `apply_swap`, `undo_swap`, `share_clock`; `freewalkswap`, on by default since 2026-12-23) — BINDING

Not in kissat (bead `SAT-playground-d96.87`; README, "Swap moves in the
free-choice walk"). A *table* is a set of L exactly-one groups of the
free-choice reading (its *rows*) and L of the walk's constraint clauses (its
*columns*) such that every column holds one member of every row, as that
member's own literal, and every member of every row lies in exactly one
column. Rows that hold L different columns then satisfy every column. With
the option on, the walk's build reads the tables (`read_tables`), starts each
table as a random permutation, and moves a row of a table only by a *swap*
(`apply_swap`): the row takes the column of the member tried, and the row that
held that column takes the row's old column. Two rows that *read alike*
(`read_classes`: in every column their members' variables have the same
readers, node for node and clause for clause, with the same sign relative to
the member literal, and no gate among them; the two slots of one group in a
golfer week) change no count the walk keeps when they swap, so that swap is
not tried. A gate reads its inputs by position, so a row a gate reads is a
class of its own (Codex review round 3, `rows_a_gate_reads_are_classes_of_
their_own`); ORs, helper clauses and constraint clauses count. Only that:
a swap that changes counts but no node's output or clause's truth is a move
(Codex review round 2: a rule "no output changed" had stalled the walk on a
table whose ORs need several such moves to fall, `a_swap_that_changes_only_
counts_is_a_move`). After a swap taken, neither row
may take back the column it gave up for `freewalkswaptenure / 2` plus up to
`freewalkswaptenure` steps, unless the move leaves fewer false clauses than
ever (a tabu with aspiration; in 60 s the prototype found models on 18 of 18
runs with it, and without it on 1 of 18 with the best of all swaps and on 15
of 18 with the walk's own rule of one false clause and 5% random moves).

- *What it may do to the run*: the walk's trajectory, and only where a table
  is read. Where none is read, or the reading is refused, or the option is
  off, the walk is the walk without the option, step for step: `State::new`
  draws one value per group in group order as before when no group is a row
  of a table, and a step's trials, choice and tabu take the old code path
  (`Cand::partner` is `NO_TABLE`). The work clock is then higher by the
  reading's work: the work-clock line's `ticks` and `work` differ by
  `table_work` exactly (`build_work` of the two walk lines differs by the
  same), and nothing else differs (`log/swapwalk-2026-12-21/same.py`). The
  option's work is paid in whole ticks (`Clock::pay_ticks`), apart from the
  units the build carries, so that what the build pays after it costs what
  it would without it. In turns and rephase slots (placements 2 and 3) the
  walk's share is counted on the work clock less `table_work`
  (`share_clock`), so the turns come due where they would without the option
  (Codex review round 2: on the whole clock the walk took 397 steps in place
  of 402); keep both, or the walk without tables is no longer the walk
  without the option there. Where tables are read the walk differs by
  design, and the search after it is the search without the walk, later
  (the walk touches nothing the search reads, as before).
- *Soundness rests on the walk's model check*: a model is answered only after
  it satisfied every clause of the input as parsed (`walk_until`, unchanged).
  The tables only decide which moves the walk tries. Keep the check mode's
  invariants: every table a permutation after every step (`State::check`:
  each row's column held by that row), and a swap's break counted over the
  clauses true before both rows changed and false after (one move, one
  `begin_move`).
- *Work and memory*: the reading is paid in one piece, in whole ticks (its
  units, 16 a tick, rounded up), before it starts, and only when it costs at most
  `freewalkswapreadticks` (100,000 K) and the build's budget also covers what the
  build has still to pay (the holders of every group at most); otherwise
  nothing is read or charged (`table_read=0`). (The reading's limit is
  `freewalkswapreadticks`; `freewalkswapticks`, 46G ticks by default since
  2026-12-23, is the walk's
  budget before the search when it read a table, in place of `freewalkticks`,
  and 0 gives it `freewalkticks`: `freewalk::first_ticks`.) Its tables are asked of the
  memory guard with `room::would_fit`, which counts no "no": a counted "no"
  raises the stop flag of the stage around the walk and would end the walk
  that runs without the option. In practice the stage's own question (a
  quarter of the limit on top of the reading's tables) covers them: under real
  limits a megabyte apart the question was never refused
  (`tests/freewalk_swap.rs`), so the refused path is tested with the question
  injected (`Walk::build_with_room`). Every list is reserved at its size
  before it is filled; nothing grows with what is found.
- *Its fields* on the `c freewalk` line, only with the option on: `tables`,
  `table_rows`, `table_read`, `table_work` (the ticks the option added to the
  build: the reading, the row classes, the tables' holders), `table_us` (the
  reading's wall time), `swap_trials`, `null_swaps` (swaps of two rows that
  read alike, not tried), `swaps`. Without the option the line is the line
  as before (tools parse it by key). The row classes are a second piece of
  the reading, paid and refused in the same way; refused, every row is a
  class of its own and every swap is tried.
- After any change: `cargo test --bin sat-solver freewalk` (once without
  `--release`: the check mode on golfer toys, the walk without tables step
  for step, the sweep of the reading's own limit, the refused memory
  question), `cargo test --test freewalk_swap` and `--test freewalk`,
  `log/swapwalk-2026-12-21/same.py` on the formulas where the strict test
  builds the walk and no table is read, and the 13 table formulas of social
  golfer (2023) at three seeds (`log/swapwalk-2026-12-21/targets.py`).

## The walk over equivalence relations (`src/freewalkrel.rs`; `freewalkrel`, on by default since 2026-12-24) — BINDING

Not in kissat (bead `SAT-playground-d96.102`; README, "A walk over equivalence
relations"). A *relation* is a set of C(n, 2) variables e(a, b), one for
every two of n elements, with the three transitivity clauses (-e(a,b) -e(a,c)
e(b,c)), (-e(a,b) -e(b,c) e(a,c)), (-e(a,c) -e(b,c) e(a,b)) for every three
elements, so that the true variables say which elements belong together. A
*cross clause* is a clause (-e -e') over pair variables of two relations. A
*pin* is a unit e. With the option on, and only where the free-choice walk
runs before the search (`freewalk=1`), the step reads the relations of the
input as parsed, tries the class size, walks over partitions into classes of
that size by exchanging two elements of two classes of one relation, and with
no cross clause false computes every other variable by unit propagation and
checks the assignment against every clause of the input.

- *What it may do to the run*: build a model, and nothing else. It derives no
  clause, fixes no variable and writes no proof line. With the option off no
  code of the step runs and no line is printed. With it on and no model
  built, the stage and the search are the ones without it, step for step,
  with the work clock higher by the step's work: the work-clock line's
  `ticks` and `work` differ by the `work=` of the step's line exactly, and no
  other exact field differs (`log/golfer-2026-12-23/relcheck.py same`,
  `tests/freewalkrel.rs`). The step runs before the free-choice reading and
  shares nothing with it; after a model, the free-choice reading and walk do
  not run (`freewalk::unread(solver, "skipped")`).
- *Soundness rests on the last check alone*: the model goes to
  `solver.freewalk.model` only after `freewalk::satisfies` accepted it on the
  input as parsed (`lits`), never on the stage's formula. The reading only
  decides which states the walk visits. Keep the reading by meaning: nothing
  in it knows a variable numbering, a counter encoding or the puzzle, and a
  clause over pair variables only that is of no kind the step knows
  (transitivity, cross, pin, the clause of all the pairs of one element)
  ends the reading (`at=pair-clause`), because the walk counts cross clauses
  only and would call a state with such a clause false a find. **And keep it
  by literal, not by sign** (bead `SAT-playground-d96.124`, 2026-12-31;
  README, "Readings that do not depend on the signs of the variables"): a
  pair variable may be written in either sign. Its literal "together" is the
  sign it has less often in the clauses of three literals (in a triangle it
  is in one clause "together" and in two "apart"), and a variable with both
  signs as often has none and is no pair (a reading that also took such a
  variable both ways cost as much as one that read every sign pattern: on
  `Kakuro-easy-115` 5.4 million records where this one makes none). The
  other clauses of three literals count too: four players in pairs, as the
  tests' generator writes them, are positive in 8 such clauses and negative
  in 6 (the clause "this player is with one of the three others" has three
  literals there), the sign "together" comes out wrong and they are not
  read (`four_players_in_pairs_are_not_read`); from five players on the
  counts give the right sign. A clause over three such
  variables is a clause of a triangle when one of its literals agrees with
  the variables' literals "together"; a set of three is a triangle when it
  has such a clause with the agreeing literal at each of its three places and
  no clause whose three literals all agree (x + y + z = 1 has that fourth
  clause, (x y z)). The records are made in one pass over the clauses into a
  list that grows, each size paid and asked of the memory guard (`grow`).
  The counts decide the sign of a pair, so other clauses of three literals
  can turn it: six copies of one transitivity clause of a relation of nine
  elements give its pair the sign "together" more often (Codex review round
  3). Where the triangles found make no relation, the candidates that are in
  no triangle are turned the other way, once, and the triangles are read
  again from the clauses with a variable of a triangle found (`triangles`
  with `near`), **when a test on the first try's triangles and counts
  leaves room for relations of one size to come of it**
  (`second_can_read`); the line then says how many were turned
  (`turned=`), or, where the test says no, how many were left
  (`untried=`). That second try cannot read a triangle all three of whose
  pairs were turned, or a relation none of whose pairs was in a triangle at
  the first try. The test is a set of consequences of relations of n
  elements (every pair in n - 2 triangles, every relation of C(n, 2) pairs,
  a pair's two counts of step 1 at least n - 2 and 2 (n - 2), a new
  triangle of one first-try pair seen at the first try as a set with one
  clause whose three literals agree and two that agree once, which the
  first try counts at no charge; four elements tested on their own, since
  there any two triangles share a pair), so where it says no, the second
  try reads no relation either (it stops at the shape of step 4, or, with
  four elements, at the elements of step 5). Where no second try is made
  the step's work is what it was without the test, to the tick. **After a
  change to what the second try reads (the near filter, the records, the
  shape, the elements) check the derivation at `second_can_read` again and
  run `the_test_before_the_second_try_never_turns_down_a_reading` with
  `SAT_FREEWALKREL_GATE_RUNS=400000`** (it compares every reading with the
  one that tries again whenever the first finds nothing). Without the test
  the second try found no relation on any of the 117 formulas of the five
  tracks where it ran and doubled the step's work on the largest
  (`velev-vliw-sat-4.0-b8`: 22.7M ticks to 43.4M); a cheaper second try
  does not help there, since those formulas pay for the pass over the
  clauses, not for the records.
  The pins, the cross clauses, the clause of one element and the values of a
  state go by that literal (`pair_lit`), never by the sign as written. Until
  2026-12-31 only the clauses with one positive literal were read, and the
  `ContextModel` formulas with half of their signs exchanged read no
  relation. **Where the reading finds nothing, its work may not grow
  measurably**: run the census of the five tracks, old build against new
  (`log/signread-2026-12-31/census.py`, `compare.py`, `report.py`), and read
  the step's work on the formulas where it stops; a reading that counts
  every clause of three literals does one more pass where the old one
  stopped at too few candidates, and that pass is the price of reading by
  literal. **A count kept in a narrow type stops at its limit, and two
  counts that both stopped there are not equal** (Codex review round 8: the
  60 transitivity clauses of six elements written 16,384 times more read no
  relation). Step 1 keeps two bytes a sign, and in the same pass the
  occurrences of a sign past 65,535 go to a table on the stack (`Over`: 512
  slots, at most 256 variables, each in one of the 16 slots from its own, so
  that an occurrence looks at 16 slots at the most, whatever the formula): a
  variable whose two counts both reach the limit is decided by its counts in
  full, for a charge of one unit. A variable that finds the table full, or no
  free slot among its 16, is counted again in full, in one more pass over
  the clauses of three literals, paid and asked of the memory guard
  (`exact_ties`, `TIED`). The table asks for no memory and charges nothing:
  its occurrences are literals of step 1's pass, which pays for every
  literal, and a probe with no bound would not be (a full table of 256
  slots looked at all of them for every occurrence of a variable it lost).
  So a formula with no variable whose two counts both reach the limit reads
  as before the table, to the tick; 15 of the 1,574 formulas of the census
  have such a variable (`log/signread-2026-12-31/tiescan/`). A second pass
  there cost 0.4% to 0.5% of the stage's ticks on the seven `pj` formulas,
  and on `6s299b685` 10.5% of a stage that ends in a refutation after 49M
  ticks, 100 ms of 13 s (`ties15/`): **count what is past a limit in the
  pass that reaches it**. A bound that reads a count after such
  a limit (the test before the second try) has to hold for a count that
  stopped: there every bound is below 65,535. **Ticks are not time here**: a tick of this reading takes 16.2
  to 28.0 ns on the eight formulas of `log/signread-2026-12-31/cost11/`,
  where the old reading took 9.8 to 26.4. After a change to the reading's
  tables, time the step on those formulas with the build before and the new
  one started at the same moment, three runs each (`cost11/run.py`). Read
  its memory one process at a time, the moment its line appears
  (`memline.py`): the free-choice reading starts right after the step, and a
  script that reads several runs one after another measures the later ones
  inside it (650 MB too much on a formula of 0.3 million variables). The
  tests: `the_reading_goes_by_literal_and_not_by_sign`,
  `formulas_without_the_relations_are_not_read_whatever_their_signs`,
  `the_walk_with_signs_exchanged_finds_the_same_models_exchanged`,
  `four_players_in_pairs_are_not_read`,
  `a_pair_whose_literal_together_is_the_more_frequent_is_turned_and_read`,
  `the_test_before_the_second_try_never_turns_down_a_reading`,
  `triangles_alone_make_no_second_try`,
  `counts_at_the_counters_limit_keep_their_order`,
  `the_counts_again_in_full_are_paid_and_asked_for` and
  `the_table_past_the_limit_keeps_each_variable_whole` (unit tests), `the_walk_answers_the_formula_with_signs_exchanged` and
  `a_pair_turned_by_repeated_clauses_is_read_on_the_second_try`
  (`tests/freewalkrel.rs`).
- *The class size is the least divisor* s of n (2 <= s <= n / 2) for which a
  random partition into classes of s, the pinned elements kept together, gives
  every other variable a value by unit propagation and no conflict. Not "the
  only one": the social golfer formulas count "at least s - 1 partners", which
  a class of s + 1 meets, so several sizes can pass (three unit tests failed
  on the rule "exactly one divisor passes"). The walk's own random numbers
  start from another seed than the trial's, so its first state is not the
  state the trial already tried.
- *Work*: one clock (`Clock::pay`), charged before the work, a piece the
  budget does not cover refused whole, the stage's stop flag read at every
  large charge and every 512 ticks. The reading has `freewalkrelreadticks`
  (100,000 K) from where the step begins. The walk has a budget of its own
  (`freewalkrelticks`, 7,200,000 K, about five minutes: the owner's decision
  of 2026-12-24, bead `SAT-playground-d96.121`; with 0 it is the budget of a
  free-choice walk that read a table, `freewalkswapticks`, or `freewalkticks`
  when that is 0 too, which it was until then), from where the reading ended,
  and **what follows a find is paid out of the same budget**: the walk leaves `kept` ticks untouched (four
  times what the propagation took when the class size was tried, and the
  check), and the propagation and the check then run under the whole budget.
  A propagation that needs more ends the step with no model (`status=walked
  end=budget at=values`). (Codex review round 1: with no budget for the end,
  a relation over four elements with a chain of 10,000 auxiliary variables
  charged 94 times the run's tick limit.) **Every copy of the walk's state is
  paid before it is made**, however cheap the step that led to it (the same
  review: 159 copies of 80,000 slots behind 1,749 charged ticks);
  `the_copies_of_the_best_state_are_paid` holds the walk's charges to the
  unit. **A loop whose length the input decides pays as it goes, not by an
  estimate made before it**: the parent links of the two union-find forests
  (the relations, the pinned sets) are paid two units a link as they are
  followed, in one helper (`find`), which also halves the path (Codex review
  round 3: 64 elements and 200,000 repeated units made 25 million unpaid
  traversals; `a_chain_of_fixed_pairs_is_paid_link_by_link` counts the links).
  Every pass of the reading charges a unit for each clause and literal it
  will touch before it touches them. A tick limit of the run bounds every
  allowance (`Allow::slack`).
- *The two constants are measured, not chosen*: 32 units a tick for the
  reading and for what follows a find (`UNITS_PER_TICK`), 16 for the walk
  (`STEP_UNITS_PER_TICK`). At 8 the walk made 44.1 million ticks a second
  where the swap moves of the free-choice walk, on the same family's table
  formula of the same size, on the same CPU minutes apart, make 23.3 million;
  the walk's budget is given in the ticks of those moves (it was shared with
  them until 2026-12-24, and "7.2G ticks is about five minutes" holds at
  their rate only), so a tick has to cost the same time in both. After a change to an inner loop of the reading or the walk,
  measure both again that way (the step's line has `work=` and `ms=`,
  `read_work=` and `read_ms=`).
- *Memory*: a table is paid by its bytes (a tick a cache line), then asked
  of the memory guard, then made, in that order and in one place
  (`room_for`, `filled`; the question goes through `room::would_fit`, which
  counts no "no": a counted one would raise the stage's stop flag and end the
  free-choice reading that follows). So a budget that is used up makes no
  table and asks no question (Codex review round 2: with no budget left the
  walk made and filled its ten tables before its first charge refused the
  work; `a_budget_that_is_used_up_makes_no_table`). No table grows with what
  is found; a table is cut to a page before it is freed (`Table::drop`).
  Refused, the step ends as `status=no-room` and the run goes on. `ROOM_LEFT`
  (tests only) answers the k-th question "no":
  `without_room_for_a_table_the_step_ends_and_asks_for_nothing_more` runs
  the step for every k.
- *Its line*, once a run with the option on: `c freewalkrel status=` `none`
  (no relation read; `at=` says where the reading stopped), `budget` (the
  reading's limit), `no-room`, `stopped`, `unfit` (a state with no false
  cross clause whose propagation or check failed; `at=`), `walked` (the
  budget ended: `end=budget` in the walk, `end=budget at=values` after it),
  `found`, `skipped why=` when the step did not run (the free-choice walk
  not first, or the stage ended before it), or `interrupted during=reading`,
  `walk` or `values` when a signal ended the run inside the step. Fields:
  `relations`, `elements`, `class`, `pairs`, `cross`, `fixed`, `read_work`,
  `read_ms`, `kept`, `steps`, `trials`, `swaps`, `perturbs`, `start_false`,
  `best`, `false`, `work`, `ms`. Tools parse it by key. **The step's progress
  is kept where the exit path of a signal can read it** (`RelWalk::told`,
  plain numbers, the walk's counters as of its last 256th step), and the step
  marks itself ended before it prints its own line: a step that can run for
  half an hour must not be reported as "skipped" by a run the time limit
  ended (Codex review round 3; `a_signal_inside_the_walk_reports_the_walk`).
- *The tool beside it* (`tools/golfer_context.py`) reads a model file with
  its signs and refuses a variable given both ways or a model of positive
  literals only, as `tools/verify_sat.py` does (Codex review round 4: it had
  kept the positive literals and accepted `1` beside `-1`). Its `check` says
  first whether the model as given satisfies every clause, then what the
  schedule is; a model whose groups are larger than s is a model of these
  formulas and is no social golfer schedule.
- After any change: `cargo test --bin sat-solver freewalkrel` (once without
  `--release`), `cargo test --test freewalkrel` (the walk's model checked, off
  means no line, the same search where nothing is read, the budget, the
  reading's limit swept, real address-space limits a megabyte apart, a signal
  inside the walk), `tools/golfer_context.py selftest`, the seven
  `ContextModel` formulas of the 2023 track at seed 0 with every model through
  `tools/verify_sat.py` (five have a find within seconds; on `8_4_9` and
  `8_4_10` the walk finds nothing and runs for its whole budget, so give those
  two a small `--freewalkrelticks` and read the step's line only), and after
  a change to what the reading takes, the
  census of the 1,146 formulas (`log/golfer-2026-12-23/relcheck.py census`):
  a relation read on a formula of another family is looked at before anything
  else, because the walk then runs for its whole budget before the search.

## One VeriPB proof (`src/proofmerge.rs`; `veripb`, off in the binary, on in `run.sh`) — BINDING

Not in kissat (bead `SAT-playground-m6x`, 2026-12-30; README, "One VeriPB proof in proof.out"). With
`--veripb=1` the proof file is one VeriPB proof, the form the SAT Competition's VeriPB check reads
(`veripb -u --cnf --elaborate KERNEL INPUT PROOF`, then `cake_pb_cnf INPUT KERNEL`). Off means off:
with the option at 0 no code of the module runs and every file of a run is as before (the same-search
check, `log/veripb-2026-12-30/samecheck3.sh`).

- *The parts.* The run writes the files of the option at 0 beside the proof file: the search's DRAT
  lines in `PROOF.drat` (binary unless ASCII was asked for), the stage's VeriPB proof in `PROOF.pbp`
  and its derived clauses in `PROOF.derived.cnf`. PROOF is made empty at the start. At an UNSAT
  answer the merge writes PROOF from the parts before the answer is printed and removes them. With any
  other answer PROOF stays empty, the DRAT part is removed, and the stage's two files stay, as they do
  with the option at 0 (a run ended by a signal leaves the DRAT part too). `run.sh` removes none of
  them. At the start the proof's path is refused
  when it is `-`, has a compressed suffix, exists and is not a regular file, or is the input, the
  output or the role file. Each part's path is refused when it is the input, the output, the role
  file, the proof file, the policy log, `SAT_POLICY_LOG_RESERVED`, `SAT_POLICY`'s weights file or the
  file behind a standard stream, by name, link or inode (`structure::part_clash`, the rule of the
  stage's own sidecars); its type is not checked. Any other earlier file at a part's path is removed
  then, whatever its type, so that a part found at the end is this run's; a file that cannot be
  removed stops the run with an error (Codex review of m6x, rounds 1 and 2).
- *The stage's proof comes first and rests on the input alone.* Every line a step writes into the
  stage's VeriPB stream, also during the search (the parity and count engines), follows from the input
  and the stream's earlier lines, never from a learned clause or a DRAT lemma. A step that cannot write
  its reasoning that way does not attach when a proof file is given (the cutting-planes engine `cuts`).
  A stream that concludes UNSAT is copied whole and is the proof. Otherwise its closing lines (`core`,
  `output`, `conclusion`, `end`) are left out, and a stream that ends with an order loaded gets
  `load_order ;` (no order) before the DRAT lines.
- *Names.* A variable below `first_new` is `x<n>`, one at or above it `k<n>`. `first_new` is the number
  of external variables right after `structure::run`: the input's, and those the stage made for the
  formula. The stage's proof numbers its proof-only variables (the parity engine's chains, the
  arithmetic pass's cells) after the formula's too, and kissat numbers its own the same way, so the two
  kinds must never share a name. **A step that makes variables for the formula makes them before
  `first_new` is read**; a variable made later is taken for kissat's own.
- *DRAT lines.* An added clause is `rup`, except a definition of a variable kissat made: a clause whose
  first literal is on a variable at or above `first_new` that no earlier DRAT line named, or on the
  variable whose definition the added clause before it began. That clause is `red` with its first
  literal made true as the witness: the RAT check with the pivot. A deletion is `del spec`. A deleted
  unit clause is left out (drat-trim ignores it, VeriPB would delete it). A clause with both literals of
  a variable is left out. A repeated literal is written once (VeriPB would read it as a coefficient of
  2). **The rule covers what variable addition and the twin blocks write: definitions pivot first, one
  variable at a time, deletions between them allowed.** A RAT lemma of another kind (a pivot that is not
  a fresh variable, two definitions interleaved) becomes a `rup` line that VeriPB rejects: run every
  new kind of DRAT line through `tools/proof_gate.py` with `--veripb=1`.
- *Errors.* An error while merging prints "the VeriPB proof could not be written", empties the proof
  file, and the run gives no answer (exit 1). The merge does not sync the file to the disk (2.5 s of
  6.2 s on a proof of 1 GB). It opens the file without truncating it: on ext4 a file truncated to
  nothing is written back to the disk at its close (the mount option `auto_da_alloc`; 2.0 s of 4.4 s on
  1 GB). Bytes of an earlier, longer file are cut off with `set_len` after the last write, and the
  close's result is checked.
- *Its line*, at an UNSAT answer: `c veripb proof stage_lines= stage_refuted= rup= red= del=
  unit_deletions= tautologies= bytes= seconds=`. Tools parse it by key.
- *The gate.* `tools/proof_gate.py` checks a proof file without parts the competition's way (VeriPB
  `--elaborate` into a named pipe that CakePB reads), when the file starts with `pseudo-Boolean proof`.
  CakePB holds its whole heap from the start (4 GB by default; `--cakepb-heap`,
  `SAT_CAKEPB_HEAP_MB`), and a formula of more than about 10 million clauses can run out of it with any
  proof. Running out of heap is a checker error, not a rejection.
- *The wrapper.* Since 2026-12-30 `run.sh` passes `--veripb=1` (the owner's route B), and the
  binary's default stays 0. The wrapper removes no part: only the binary knows which files are its
  own (two review rounds found files that a removal by name took). It passes
  `SAT_POLICY_LOG_RESERVED` to every run, its own lines first and then any list the caller set, so
  that the binary refuses a part or a sidecar that is one of the wrapper's files, the file behind its
  stdout or stderr, or a file the caller reserved. Never list the parts there: the
  binary checks its own parts against that list. A tool that reads
  `run.sh`'s `proof.out` sends a file that begins with `pseudo-Boolean proof` to `tools/proof_gate.py`,
  as `tools/smoke_test.sh` and `tools/bench.sh` do.
- *After any change:* `cargo test --release --bin sat-solver proofmerge`, `cargo test --release --test
  veripb` (and once without `--release`), the same-search check (`log/veripb-2026-12-30/samecheck3.sh`
  with the new build), and a sample of the default's refutations through
  `log/veripb-2026-12-30/validity.py`, read with `read_val.py`.
