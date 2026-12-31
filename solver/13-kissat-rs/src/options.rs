// Port of src/options.h + src/options.c (kissat 4.0.4).
//
// Reference build flags (per CONVENTIONS.md): NDEBUG defined; LOGGING, QUIET,
// EMBEDDED, NOPTIONS, SAT, UNSAT all undefined. Consequently:
//   - DBGOPT `check`, LOGOPT `log`, EMBOPT `embedded` are compiled OUT and do
//     not appear in the table or the struct (158 options remain).
//   - NQTOPT `profile`, `quiet`, `statistics`, `verbose` are IN.
//   - TARGET_DEFAULT = 1, STABLE_DEFAULT = 1, RESTARTINT_DEFAULT = 1.
//   - Options are runtime-mutable i32 fields (the !NOPTIONS variant); the
//     NOPTIONS compile-time-constant variant is not ported.
//
// PORT NOTE: `kissat_options_print_value` is declared in options.h but never
// defined anywhere in the kissat 4.0.4 sources (dead declaration) — not ported.
// PORT NOTE: `check_table_sorted`, `check_ranges`, `check_name_length` are
// NDEBUG-off/`kissat_fatal` sanity checks over a compile-time table; they are
// covered here by unit tests instead of runtime checks.
// PORT NOTE: `format_value`/`format_count` below are a local transliteration of
// `kissat_format_value`/`format_count` from format.c (only the pieces
// options.c needs), producing byte-identical text; format.c's ring buffer is C
// memory management with no output effect and is not reproduced here.

// From options.h (also used by config.rs):
pub const TARGET_SAT: i32 = 2;
pub const TARGET_DEFAULT: i32 = 1;

pub const STABLE_DEFAULT: i32 = 1;
pub const STABLE_UNSAT: i32 = 0;

pub const RESTARTINT_DEFAULT: i32 = 1;
pub const RESTARTINT_SAT: i32 = 50;

/// C: `kissat_options_max_name_buffer_size`.
pub const OPTIONS_MAX_NAME_BUFFER_SIZE: usize = 32;

/// C: `struct opt` (the !NOPTIONS variant). `value` is the default value; the
/// runtime-mutable values live in `Options`.
pub struct OptionEntry {
    pub name: &'static str,
    pub value: i32,
    pub low: i32,
    pub high: i32,
    pub description: &'static str,
}

macro_rules! kissat_options {
    ($(($name:ident, $value:expr, $low:expr, $high:expr, $desc:expr),)*) => {
        /// C: `struct options` — one runtime-mutable `int` per option, in
        /// exact OPTIONS-table order.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct Options {
            $(pub $name: i32,)*
        }

        impl Default for Options {
            /// C: `kissat_init_options` default assignment.
            fn default() -> Self {
                Options { $($name: $value,)* }
            }
        }

        /// C: `static const opt table[]` — sorted by `strcmp` on name
        /// (asserted by `check_table_sorted` in the C debug build).
        pub static OPTION_TABLE: &[OptionEntry] = &[
            $(OptionEntry {
                name: stringify!($name),
                value: $value,
                low: $low,
                high: $high,
                description: $desc,
            },)*
        ];

        impl Options {
            /// Field access by option name. C does this with pointer
            /// arithmetic (`(int *) options + (o - table)`); the name is the
            /// same unique key.
            fn value_by_name(&self, name: &str) -> Option<i32> {
                $(if name == stringify!($name) { return Some(self.$name); })*
                None
            }

            fn value_mut_by_name(&mut self, name: &str) -> Option<&mut i32> {
                $(if name == stringify!($name) { return Some(&mut self.$name); })*
                None
            }
        }
    };
}

kissat_options! {
    (ands, 1, 0, 1, "extract and eliminate and gates"),
    // Not in kissat (epic SAT-playground-bp3, src/assume.rs): limits for one
    // question of the incremental test mode (`inccnf`); -1 is none
    (assumeconflicts, -1, -1, i32::MAX, "conflict limit for one solve under assumptions"),
    (assumeticks, -1, -1, i32::MAX, "work limit for one solve under assumptions (K)"),
    (backbone, 1, 0, 2, "binary clause backbone (2=eager)"),
    (backboneeffort, 20, 0, 100_000, "effort in per mille"),
    (backbonemaxrounds, 1000, 1, i32::MAX, "maximum backbone rounds"),
    (backbonerounds, 100, 1, i32::MAX, "backbone rounds limit"),
    (bigbigfraction, 990, 0, 1000, "big binary clause fraction per mille"),
    (bump, 1, 0, 1, "enable variable bumping"),
    (bumpreasons, 1, 0, 1, "bump reason side literals too"),
    (bumpreasonslimit, 10, 1, i32::MAX, "relative reason literals limit"),
    (bumpreasonsrate, 10, 1, i32::MAX, "decision rate limit"),
    // Not in kissat: the count and alldifferent engine (src/card.rs, plan
    // plan/count-and-hall-lemmas-plan.md). On by default since 2026-11-02,
    // the owner's call after the two-seed 400-cell run (651/645 off/on) and
    // eight fresh seeds on the 47 cells it changes under a work budget
    // (341/346): neutral in solved count, 0.3% of the work in its read, the
    // same search per conflict; the 2026 holdout not consulted.
    (card, 1, 0, 1, "count and alldifferent lemmas in search"),
    // Networks whose rows are recovered counts that want two or more, read
    // once at the root (bead SAT-playground-d96.19). On by default since
    // 2026-12-06, the owner's call (bead SAT-playground-d96.21): on the 1,169
    // formulas of the 2023, 2024 and 2025 tracks a network forms on 84 and the
    // read refutes two, one of them a 2025 timetable formula whose answer was
    // not known; everywhere else the search is the same and the build and the
    // read cost 0.35G work units over all three tracks. The 2026 holdout not
    // consulted. Every stock option list gives --carddemand=0 (tests and tools
    // turn the engine back on alone on top of that list).
    (carddemand, 1, 0, 1, "card engine: counts as rows against at-most-one groups, read once at the root"),
    // Not in kissat (bead SAT-playground-d96.51, 2026-12-21; src/cardcover.rs):
    // the at-most-one constraints of that read chosen to make the bound
    // smallest. A bit mask: 1 the maximal cliques of the "not
    // both" clauses over the counts' literals, a greedy cover, and where that
    // cover is not short a helper solver's cover by fewer cliques; 2 the count
    // reader's at-most-one constraints as caps too. carddemandcoverticks is
    // the work limit of the clique search and the helper's questions.
    // Both parts are on by default since 2026-12-23, the owner's call of
    // 2026-12-22 ("1. All 5 on by default"; bead d96.105) after the run of
    // the five steps of 2026-12-21 together on the 1,169 formulas of the
    // 2023, 2024 and 2025 tracks (bead d96.104, README "The five steps of
    // 2026-12-21 together"): 1,016 solved against 995; of the 21 gains with a
    // cause 2 are this step's, for 0.2G work units of its own over them all.
    // The stock path gives --carddemandcover=0.
    (carddemandcover, 3, 0, 3, "card engine: caps of that read chosen to make the bound smallest (1 cliques, 2 the reader's at-most-one constraints)"),
    (carddemandcoverticks, 20_000, 0, i32::MAX, "card engine: work limit of that choice (K)"),
    (carddemandticks, 20_000, 0, i32::MAX, "card engine: work limit of that read (K)"),
    (cardeffort, 50, 0, 100_000, "card engine work cap (per mille of search ticks, 0 none)"),
    (cardforced, 1, 0, 1, "card engine: forced literals as well as conflicts"),
    (cardgrow, 8, 0, 30, "card engine: empty looks double the interval up to 2^this"),
    (cardint, 100, 0, i32::MAX, "card engine: conflicts between looks"),
    (cardkinds, 7, 0, 7, "card engine: networks used, 1 counts, 2 grids, 4 tied counts"),
    (cardlook, 0, 0, i32::MAX, "card engine: most kiloticks for one look, 0 none"),
    (cardmaxlen, 64, 1, i32::MAX, "card engine: longest lemma used"),
    (cardmaxper, 8, 1, i32::MAX, "card engine: forced literals per network look"),
    (cardminlen, 3, 0, i32::MAX, "card engine: shortest reason for a forced literal"),
    (cardminrows, 0, 0, i32::MAX, "card engine: fewest rows of a grid used"),
    (cardmulti, 0, 0, 1, "card engine: networks of several counts"),
    (cardproofmax, 200_000, 0, i32::MAX, "card engine: proof terms for one constraint (K)"),
    (cardprooftotal, 2_000_000, 0, i32::MAX, "card engine: proof terms for all constraints (K)"),
    (cardreadticks, 100_000, 0, i32::MAX, "card engine: reading work limit (K)"),
    (cardrestart, 0, 0, 1, "card engine: look just before a restart"),
    (cardroot, 0, 0, 1, "card engine: root clauses from tight networks"),
    (cardrootmax, 100_000, 0, i32::MAX, "card engine: most root clauses"),
    (cardyield, 8, 0, 30, "card engine: a network finding nothing sits out up to 2^this looks"),
    (chrono, 1, 0, 1, "allow chronological backtracking"),
    (chronolevels, 100, 0, i32::MAX, "maximum jumped over levels"),
    (compact, 1, 0, 1, "enable compacting garbage collection"),
    (compactlim, 10, 0, 100, "compact inactive limit (in percent)"),
    (congruence, 1, 0, 1, "congruence closure on extracted gates"),
    (congruenceandarity, 1_000_000, 2, 50_000_000, "AND gate arity limit"),
    (congruenceands, 1, 0, 1, "extract AND gates for congruence closure"),
    (congruencebinaries, 1, 0, 1, "extract certain binary clauses"),
    (congruenceites, 1, 0, 1, "extract ITE gates for congruence closure"),
    (congruenceonce, 0, 0, 1, "congruence closure only initially"),
    (congruencexorarity, 4, 2, 20, "congruence XOR gate arity limit"),
    (congruencexorcounts, 2, 1, i32::MAX, "XOR counting rounds"),
    (congruencexors, 1, 0, 1, "extract XOR gates for congruence closure"),
    // Not in kissat (2026-11-14, bead SAT-playground-d96.8.5): decide the
    // control variables first (src/control.rs), the set from SAT_CTL_VARS
    // for the measurement step. Off by default
    (ctlfirst, 0, 0, 1, "decide the control variables (SAT_CTL_VARS) first"),
    // the control reading's own work limit (K), when SAT_CTL_VARS is unset
    (ctlreadticks, 3_000_000, 1, i32::MAX, "control reading work limit (K)"),
    // Not in kissat (2026-11-14, bead SAT-playground-d96.8.5): split on the
    // control variables before the search, each case in a sub-solver
    // (src/control.rs). On by default since 2026-11-18, the owner's call
    // (bead d96.8.7), in two stages (ctlsplitassume below). On the 400 cells
    // of 2025 at seeds 2 and 3 it solved 687 v 681: and-11, and-12 and
    // and-15 at both seeds. It fires on the four oisc cells only; on every
    // other cell the search is the same and the reading is added (0.36% of
    // the work). The split's proofs on the oisc cells are not verified: 24
    // hours of drat-trim gave no verdict (bead d96.8.9). The stock kissat
    // path adds --ctlsplit=0
    (ctlsplit, 1, 0, 2, "split on the control variables (SAT_CTL_VARS) first: 1 split, 2 probe"),
    // Not in kissat (2026-11-15, epic SAT-playground-bp3 step 5): the split
    // in two stages.  A case is first a question to one case solver, under
    // assumptions (src/assume.rs), within ctlsplitassumeload percent of one
    // load of the formula; only a case that leaves open goes to a fresh
    // sub-solver.  On by default since 2026-11-18, with ctlsplit; 0 is the
    // one-stage split, a fresh sub-solver for every case
    (ctlsplitassume, 1, 0, 1, "control split: cases first as questions to one case solver"),
    (ctlsplitassumeload, 100, 1, 100_000, "control split: work for one such question (percent of a load)"),
    (ctlsplitbits, 6, 1, 12, "control split bits a level"),
    (ctlsplitcase, 3_000_000, 1, i32::MAX, "control split work a case (K)"),
    // a formula of more input clauses is neither kept nor read: the copy and
    // the reading of 2025's 158M-clause 9.normalised passed 16 GB; the same
    // limit as freereadclauses, past which the structure buffer overflows
    (ctlsplitclauses, 50_000_000, 0, i32::MAX, "control split formula clause limit"),
    (ctlsplitlevels, 3, 1, 4, "control split levels"),
    // a case costing this many ticks a literal of the formula on average is a
    // search, not a fall to propagation: the split stops (after four cases)
    (ctlsplitratio, 16, 1, 100_000, "control split stop: mean ticks a case per literal"),
    (ctlsplitticks, 40_000_000, 1, i32::MAX, "control split work in all (K)"),
    // Not in kissat (epic SAT-playground-d96.31, the owner's request of
    // 2026-12-09; src/cuts.rs): cutting-planes conflict analysis over the
    // cardinality constraints the structure pass recovers. Off by default.
    // The engine attaches only when constraints were recovered and the run
    // writes no proof (a learned constraint has no proof yet). cutskeep is
    // the number of learned constraints kept (thousands; the oldest go at a
    // rebuild), cutssize the most literals of a kept constraint (0 any),
    // cutssteps the most resolution steps of one analysis, cutseffort the
    // engine's work as a share of the search ticks past which it stops for
    // the run (per mille, 0 none).
    (cuts, 0, 0, 1, "cutting-planes conflict analysis over recovered cardinality constraints"),
    (cutseffort, 0, 0, 100_000, "cutting-planes engine work cap (per mille of search ticks, 0 none)"),
    (cutskeep, 100, 1, 100_000, "cutting-planes engine: learned constraints kept (K)"),
    (cutssize, 2000, 0, i32::MAX, "cutting-planes engine: most literals of a kept constraint (0 any)"),
    (cutssteps, 10_000, 1, i32::MAX, "cutting-planes engine: most resolution steps of one analysis"),
    (decay, 50, 1, 200, "per mille scores decay"),
    (definitioncores, 2, 1, 100, "how many cores"),
    (definitions, 1, 0, 1, "extract general definitions"),
    (definitionticks, 1_000_000, 0, i32::MAX, "kitten ticks limits"),
    (defraglim, 75, 50, 100, "usable defragmentation limit in percent"),
    (defragsize, 1 << 18, 10, i32::MAX, "size defragmentation limit"),
    (eagersubsume, 4, 0, 4, "eagerly subsume previous learned clauses"),
    (eliminate, 1, 0, 1, "bounded variable elimination BVE"),
    (eliminatebound, 16, 0, 1 << 13, "maximum elimination bound"),
    (eliminateclslim, 100, 1, i32::MAX, "elimination clause size limit"),
    (eliminateeffort, 100, 0, 2000, "effort in per mille"),
    (eliminateinit, 500, 0, i32::MAX, "initial elimination interval"),
    (eliminateint, 500, 10, i32::MAX, "base elimination interval"),
    (eliminateocclim, 2000, 0, i32::MAX, "elimination occurrence limit"),
    (eliminaterounds, 2, 1, 10_000, "elimination rounds limit"),
    (emafast, 33, 10, 1_000_000, "fast exponential moving average window"),
    (emaslow, 100_000, 100, 1_000_000, "slow exponential moving average window"),
    (equivalences, 1, 0, 1, "extract and eliminate equivalence gates"),
    (extract, 1, 0, 1, "extract gates in variable elimination"),
    (factor, 1, 0, 1, "bounded variable addition"),
    (factorcandrounds, 2, 0, i32::MAX, "candidates reduction rounds"),
    (factordelay, 4, 0, 12, "delaying factor"),
    // Not kissat's default, which is 50: 0 since 2026-12-06, the owner's
    // call ("A. One round") after the 2023 track was read (bead
    // SAT-playground-ayv.3; README "One round of variable addition"). With 0
    // variable addition runs in its first round only, on clauses of kissat's
    // own size. It keeps what the two-literal setting of 2026-12-04 was
    // chosen for (the three mp1-Nb7 models, 6 of 6 runs; the twelve oski
    // proofs the checker finishes) and does not lose the four or_randxor
    // formulas of 2023 as that setting did. In solved runs it is level: 1,316
    // against 1,318 of 1,562 on 2024 and 2025 at seeds 4 and 5, 291 against
    // 293 of 388 on 2023. The stock kissat path adds --factoreffort=50
    (factoreffort, 0, 0, 1_000_000, "bounded variable effort in per mille"),
    (factorhops, 3, 1, 10, "structural factoring heuristic hops"),
    (factoriniticks, 700, 1, 1_000_000, "initial ticks ticks in millions"),
    // kissat's default again since 2026-12-06 (it was 2, two-literal clauses
    // only, from 2026-12-04; see factoreffort above). The stock option lists
    // keep --factorsize=5 for the builds of those two days
    (factorsize, 5, 2, i32::MAX, "bounded variable addition clause size"),
    (factorstructural, 0, 0, 1, "structural bounded variable addition"),
    // Not in kissat (src/twin.rs; bead SAT-playground-d96.49): complete
    // blocks of short clauses read as twin classes of literals and written
    // with one new variable each, in the initial preprocessing right before
    // kissat's own variable addition. 1 writes them, 2 only screens and
    // reports (for a census). It runs only with factor on. On by default
    // since 2026-12-23, the owner's call after the run of the five steps
    // (see carddemandcover): 6 of the 21 gains, a search changed on 23 of the
    // 1,169 formulas, and at most 9.3 s where it writes nothing (107 million
    // short clauses). A refutation after a rewrite may need
    // tools/twin_gate.py in place of tools/proof_gate.py to be checked in
    // reasonable time. The stock path gives --factortwin=0.
    // factortwinmin is the fewest clauses a block must remove,
    // factortwinrounds the most rounds, factortwinshare the share of the
    // short clauses (per mille) the screen's blocks must remove before any
    // is written, factortwinsize the longest clause read, factortwinticks
    // its own work limit in thousands of ticks
    (factortwin, 1, 0, 2, "twin blocks written with new variables (2 = report only)"),
    (factortwinmin, 16, 1, i32::MAX, "twin blocks: fewest clauses a block removes"),
    (factortwinrounds, 16, 1, 1000, "twin blocks: most rounds"),
    (factortwinshare, 100, 0, i32::MAX, "twin blocks: least share of short clauses removed (per mille)"),
    (factortwinsize, 3, 2, 5, "twin blocks: longest clause read"),
    (factortwinticks, 1_000_000, 0, i32::MAX, "twin blocks: work limit (K)"),
    (fastel, 0, 0, 1, "initial fast variable elimination"),
    (fastelclslim, 100, 1, i32::MAX, "fast elimination clause length limit"),
    (fastelim, 8, 1, 1000, "fast elimination resolvents limit"),
    (fasteloccs, 100, 1, 1000, "fast elimination occurrence limit"),
    (fastelrounds, 4, 1, 1000, "fast elimination rounds"),
    (fastelsub, 1, 0, 1, "forward subsuming fast variable elimination"),
    (flushproof, 0, 0, 1, "flush proof lines immediately"),
    (focusedtiers, 1, 0, 1, "always used focused mode tiers"),
    (forcephase, 0, 0, 1, "force initial phase"),
    (forward, 1, 0, 1, "forward subsumption in BVE"),
    (forwardeffort, 100, 0, 1_000_000, "effort in per mille"),
    // Not in kissat (2026-11-09, bead SAT-playground-d96.2.4.1): the
    // free-choice reading (src/freeread.rs), the census's roles read in the
    // structure pass, last, with a work limit of its own. Off by default; 1
    // prints its counts, 2 also checks them by simulation
    // (tools/free_read_check.py). The walk over the choices (bead
    // d96.2.4.2, on by default) reads through it, so the reading runs
    // whenever the walk is on, printed or not. Its work is counted 16 units to a
    // tick (bead d96.2.5); freereadticks 625,000 K, 10G units, covers every
    // lockchart (at most 0.64G units), oddball (7.1G) and mp1 cell of 2025
    // and cuts 10 of the 381 cells read (six GP cells, ncc_none and three
    // anonymous cells, 10.1-44.0G units)
    (freeread, 0, 0, 2, "free-choice reading: 1 print its counts, 2 also simulate"),
    // freereadclauses (2026-11-09, bead d96.2.4.2): the reading's own buffer
    // limit. With the reading or the walk on, the structure pass buffers up
    // to this many clauses; past structclauses the other passes stay off, as
    // on an overflow, and only the reading runs, so the oddball tto cells
    // (19-47M clauses) are read without turning the passes on for them
    (freereadclauses, 50_000_000, 0, i32::MAX, "free-choice reading clause limit"),
    (freereadticks, 625_000, 0, i32::MAX, "free-choice reading work limit (K)"),
    // Not in kissat (2026-11-09, bead SAT-playground-d96.2.4.2): the
    // free-choice walk (src/freewalk.rs), the prototype tools/free-walk in
    // the solver. On by default since 2026-11-12, the owner's call after the
    // 400-cell run (bead d96.2.5): first, the strict test, 7,200,000 K; at
    // fresh seeds 2 and 3 it solved 681 v 673, the whole gain lockchart, and
    // on the cells the test turns down the search is the stock one. The
    // stock kissat path adds --freewalk=0. Where it runs: 1 once before the search
    // within freewalkticks, 2 in turns with the search at freewalkshare of
    // the work clock (a turn once it is owed freewalkturn), 3 in kissat's
    // walking rephase slots at that share. freewalktest picks the cells: 1
    // strict, 2 loose, 3 broad (the decision of d96.2.3). The walk's own
    // settings are the prototype's: 16 candidates a step, 5% random moves,
    // every false clause weighted, smoothing every third bump, weighted and
    // plain phases of freewalkphase each: 575,000 K is the prototype's 30 s
    // on lockchart group 2 (about 71 s on group 1, where a walk tick takes
    // 2.4 times as long). freewalkticks 7,200,000 K is about 1,000-1,200 s of
    // walking on group 1, where the walk found models at 2.71G and 3.60G
    // ticks in the run (about 380 s on group 2, where every model took at
    // most 4.42G); a turn of 10,000 K is about half a second on group 2
    (freewalk, 1, 0, 3, "free-choice walk: 1 first, 2 turns, 3 rephase slots"),
    (freewalkcands, 16, 1, 1024, "free-choice walk candidates a step"),
    (freewalknoise, 50, 0, 1000, "free-choice walk random moves (per mille)"),
    (freewalkphase, 575_000, 0, i32::MAX, "free-choice walk phase length (K, 0 weighted only)"),
    // Not in kissat (2026-12-23, bead SAT-playground-d96.102; README, "A
    // walk over equivalence relations"; src/freewalkrel.rs): on by
    // default since 2026-12-24, the owner's call (bead
    // SAT-playground-d96.122, "D5 - ON with a budget of its own of about 5
    // mins") after the runs of bead d96.102: ContextModel_output_6_4_6 and
    // 8_4_8 of the 2023 track get a model in 16 of 16 runs where the
    // default had none in 16, and where no relation is read (1,106 of the
    // 1,146 formulas of the three tracks) the reading costs 17,000 ticks in
    // the middle and 39.6M at the most. The stock path gives --freewalk=0
    // and --freewalkrel=0. Before the free-choice reading, where the walk runs first
    // (freewalk=1): variables "these two elements are in the same class"
    // with their transitivity clauses are read as equivalence relations
    // (the social golfer formulas written as relations between players, a
    // relation a week), the class size is the one divisor of the number of
    // elements for which unit propagation computes every other variable
    // from the classes, and a walk that exchanges two elements of two
    // classes looks for a state with no clause "not both pairs" false; a
    // model is checked against every clause of the input before it is
    // answered. It derives nothing. freewalkrelreadticks is the most work
    // of the reading. freewalkrelticks is the walk's own budget, in K: 7.2G
    // ticks, about 5 minutes at the 24 to 25 million ticks a second such a
    // walk does with 32 runs at a time (the owner's decision of 2026-12-24,
    // bead SAT-playground-d96.121: "ON with a budget of its own of about 5
    // mins"; every find on the seven formulas of the 2023 track came within
    // 71 s). Until then the walk had the budget of a free-choice walk that
    // read a table (freewalkswapticks, 30 minutes), so that where it found
    // nothing the search got no turn in a run of 30 minutes; 0 gives it that
    // budget again (freewalkswapticks; freewalkticks when that is 0 too).
    // Its tabu tenure is the swap moves' (freewalkswaptenure). Where no
    // relation is read the search is the one without the option, with the
    // work clock higher by the reading's work exactly.
    (freewalkrel, 1, 0, 1, "walk over equivalence relations before the search"),
    (freewalkrelreadticks, 100_000, 0, i32::MAX, "walk over relations reading work limit (K)"),
    (freewalkrelticks, 7_200_000, 0, i32::MAX, "walk over relations budget (K, 0 the budget of a walk with tables)"),
    (freewalkshare, 250, 1, 990, "free-choice walk share of the work (per mille)"),
    (freewalksmooth, 3, 0, 1_000_000, "free-choice walk weight smoothing interval"),
    (freewalksteps, 0, 0, i32::MAX, "free-choice walk step limit (0 none)"),
    // Not in kissat (2026-12-21, bead SAT-playground-d96.87): swap moves on
    // two-way tables in the free-choice walk; on by default since
    // 2026-12-23, the owner's call after the run of the five steps (see
    // carddemandcover): 7 of the 21 gains, all social golfer tables. With it
    // the walk's build reads tables: exactly-one groups as rows and constraint
    // clauses as columns, each column holding one member of every row, every
    // member in one column, as many columns as rows (the social golfer
    // tables: per week, slots and players). Each table starts as a
    // permutation, and a row's move swaps its column with the row that holds
    // the column it moves to, so every row and column stays exactly one. A
    // row may not take back the column it gave up for freewalkswaptenure / 2
    // plus up to freewalkswaptenure steps, unless the move gives fewer false
    // clauses than ever (the tabu of Dotu and Van Hentenryck's search; in
    // 60 s the prototype tools/golfer_swap.py found models on 18 of 18 runs
    // with it, and without it on 1 of 18 with the best of all swaps and on
    // 15 of 18 with the walk's own rule). Where no table is read the walk
    // is the walk without the option, step for step, and the work clock is
    // higher by the reading's work exactly. freewalkswapreadticks is the most
    // the reading may cost (K); a reading that would cost more is not done.
    // freewalkswapticks is the walk's budget before the search (placement 1)
    // when it read a table, in K: 46G ticks, 30 to 32 minutes at the 23.9 to
    // 25.1 million ticks a second such walks did in the run of the five steps
    // (32 runs at a time); the owner's call of 2026-12-22 ("Set the time limit
    // for swap search to 30 mins"). So in a run of 30 minutes the walk has the
    // whole run, as it had there, and in a longer one the search gets its turn
    // after it. 0 gives such a walk freewalkticks, as any walk. Of 21 runs of
    // the seven hard golfer tables 17 find a model with 40G ticks and with
    // the whole run, 10 with freewalkticks. The stock path gives
    // --freewalkswap=0, and without a table the option is not used.
    (freewalkswap, 1, 0, 1, "free-choice walk swap moves on two-way tables"),
    (freewalkswapreadticks, 100_000, 0, i32::MAX, "free-choice walk table reading work limit (K)"),
    (freewalkswaptenure, 10, 0, 1_000_000, "free-choice walk swap tabu tenure (steps)"),
    (freewalkswapticks, 46_000_000, 0, i32::MAX, "free-choice walk budget with tables read (K, 0 freewalkticks)"),
    (freewalktest, 1, 1, 3, "free-choice walk cells: 1 strict, 2 loose, 3 broad"),
    (freewalkticks, 7_200_000, 0, i32::MAX, "free-choice walk budget run first (K)"),
    (freewalkturn, 10_000, 1, i32::MAX, "free-choice walk turn length (K)"),
    (freewalkweights, 2, 0, 2, "free-choice walk weights: 1 clause, 2 all false"),
    // Not in kissat (2026-10-15, bead SAT-playground-1v2.7): the parity
    // engine, XOR reasoning inside search (src/gauss.rs); on by default
    // since 2026-10-18 (lazy reasons; the four-arm 400-cell run of
    // 2026-10-17: 311 v 308 and 315 v 311, no unsatisfiable loss on
    // either seed, par32-2 and Circuit_multiplier29 gained on both). The
    // stock path is --gauss=0 with the struct* options at 0. gausslimit
    // caps the matrix (rows times columns, in
    // millions of bits); gaussyield stops the engine for the run when,
    // at a window of its work, its propagations and conflicts per
    // million ticks of its work fall below this (on par32-2 the yield is
    // about 560, on the cells where it only burns work below 1);
    // gausseffort caps the engine's work at this share of the search
    // ticks (per mille), 0 for no cap: a cell the engine solves takes
    // more engine work than search work, so this is a guard, not a default.
    (gauss, 1, 0, 1, "parity engine: XOR reasoning inside search"),
    (gausseffort, 0, 0, 100_000, "parity engine work cap (per mille of search ticks, 0 none)"),
    (gausslimit, 256, 1, 100_000, "parity engine matrix size cap (M bits)"),
    // Not in kissat. Since 2026-12-14 the engine also reads a parity
    // constraint that lacks some of its clauses when a shorter clause of
    // the formula subsumes each missing one (x xor y xor z = 0 with
    // (x y -z) missing and (x y) there). src/structparity.rs, `subsumed`.
    // It acts only with gauss on, and only on the engine's reading: the
    // parity pass reads the constraints as the formula writes them
    (gausssubsumed, 1, 0, 1, "parity engine: read a constraint with a clause that a shorter clause subsumes"),
    (gausswindow, 65536, 1, i32::MAX, "parity engine yield check window (K ticks of its work)"),
    (gaussyield, 20, 0, 1_000_000, "parity engine minimum yield (propagations per M ticks, 0 none)"),
    // Not in kissat (2026-11-23, bead SAT-playground-d96.14.9; an
    // experiment, all off): nudges toward the variables a role file calls
    // real unknowns (src/guide.rs). `guide` turns the module on; each other
    // option is one nudge and does nothing without it.
    (guide, 0, 0, 1, "nudges toward the real unknowns (SAT_ROLE_FILE, SAT_GUIDE_ROLES)"),
    (guidebump, 0, 0, 1_000_000, "stable mode: score bump of a preferred variable (percent, 0 as usual)"),
    (guidecause, 0, 0, 1_000_000, "reasons walked back from a conflict to bump the preferred variables behind it"),
    (guidefront, 0, 0, 1, "focused mode: preferred variables of a conflict go to the queue's front last"),
    (guideinit, 0, 0, 1, "preferred variables start at the front of the queue with one bump"),
    (guidephase, 0, 0, 2, "value tried on a variable with a preferred value: 1 true, 2 false"),
    (guidephaseshare, 100, 0, 100, "share of those decisions that take the preferred value (percent)"),
    (guideprotect, 0, 0, 1, "preferred variables are not eliminated"),
    (guiderandec, 0, 0, 1, "random decisions are drawn from the preferred variables"),
    (guiderestart, 0, 0, 1000, "decisions after each restart taken from the preferred variables"),
    (guidewalk, 0, 0, 1_000_000, "local search: weight of a preferred variable's flip (percent, 0 as usual)"),
    (guidewarm, 0, 0, 1, "warm-up before a local search sets the preferred variables first"),
    (guidewindow, 0, 0, 65536, "focused mode: a preferred variable among the next W of the queue is taken"),
    (ifthenelse, 1, 0, 1, "extract and eliminate if-then-else gates"),
    // Not in kissat (epic SAT-playground-bp3, src/assume.rs): the test mode
    // that reads an incremental CNF file ("p inccnf", then `a` lines) and
    // answers every question with the same solver.  Off by default
    (inccnf, 0, 0, 1, "read incremental CNF and answer each 'a' line (test mode)"),
    (incremental, 0, 0, 1, "enable incremental solving"),
    (jumpreasons, 1, 0, 1, "jump binary reasons"),
    (lucky, 1, 0, 1, "try some lucky assignments"),
    (luckyearly, 1, 0, 1, "lucky assignments before preprocessing"),
    (luckylate, 1, 0, 1, "lucky assignments after preprocessing"),
    // Not in kissat: a memory limit the solver is told of (src/room.rs);
    // 0 leaves the process's own address-space limit as the only one
    (memlimit, 0, 0, i32::MAX, "memory limit in MB that optional passes keep under (0=process limit)"),
    // Not in kissat: an optional pass asks for the room of its whole run
    // before it starts; with 0 it starts on the room of its first tables
    // and stops part way when the next one does not fit (src/room.rs)
    (memwhole, 1, 0, 1, "optional passes ask for all their memory before they start"),
    (mineffort, 10, 0, i32::MAX, "minimum absolute effort in millions"),
    (minimize, 1, 0, 1, "learned clause minimization"),
    (minimizedepth, 1000, 1, 1_000_000, "minimization depth"),
    (minimizeticks, 1, 0, 1, "count ticks in minimize and shrink"),
    (modeinit, 1000, 10, 100_000_000, "initial focused conflicts limit"),
    (modeint, 1000, 10, 100_000_000, "focused conflicts interval"),
    // Not in kissat. Value 2 measures the cost without applying the prediction.
    (modeselect, 0, 0, 2, "choose search mode from input (1 apply, 2 report only)"),
    (otfs, 1, 0, 1, "on-the-fly strengthening"),
    (phase, 1, 0, 1, "initial decision phase"),
    (phasesaving, 1, 0, 1, "enable phase saving"),
    (preprocess, 1, 0, 1, "initial preprocessing"),
    (preprocessbackbone, 1, 0, 1, "backbone preprocessing"),
    (preprocesscongruence, 1, 0, 1, "congruence preprocessing"),
    (preprocessfactor, 1, 0, 1, "variable addition preprocessing"),
    (preprocessprobe, 1, 0, 1, "probing preprocessing"),
    (preprocessrounds, 1, 1, i32::MAX, "initial preprocessing rounds"),
    (preprocessweep, 1, 0, 1, "sweep preprocessing"),
    (probe, 1, 0, 1, "enable probing"),
    (probeinit, 100, 0, i32::MAX, "initial probing interval"),
    (probeint, 100, 2, i32::MAX, "probing interval"),
    (proberounds, 2, 1, i32::MAX, "probing rounds"),
    (profile, 2, 0, 4, "profile level"),
    (promote, 1, 0, 1, "promote clauses"),
    (quiet, 0, 0, 1, "disable all messages"),
    (randec, 1, 0, 1, "random decisions"),
    (randecfocused, 1, 0, 1, "random decisions in focused mode"),
    (randecinit, 500, 0, i32::MAX, "random decisions interval"),
    (randecint, 500, 0, i32::MAX, "initial random decisions interval"),
    (randeclength, 10, 1, i32::MAX, "random conflicts length"),
    (randecstable, 0, 0, 1, "random decisions in stable mode"),
    (reduce, 1, 0, 1, "learned clause reduction"),
    (reducehigh, 900, 0, 1000, "high reduce fraction per mille"),
    (reduceinit, 1000, 2, 100_000, "initial reduce interval"),
    (reduceint, 1000, 2, 100_000, "base reduce interval"),
    (reducelow, 500, 0, 1000, "low reduce fraction per mille"),
    (reluctant, 1, 0, 1, "stable reluctant doubling restarting"),
    (reluctantint, 1 << 10, 2, 1 << 15, "reluctant interval"),
    (reluctantlim, 1 << 20, 0, 1 << 30, "reluctant limit (0=unlimited)"),
    (reorder, 2, 0, 2, "reorder decisions (1=stable-mode-only)"),
    (reorderinit, 10_000, 0, 100_000, "initial reorder interval"),
    (reorderint, 10_000, 1, 100_000, "base reorder interval"),
    (reordermaxsize, 100, 2, 256, "reorder maximum clause size"),
    (rephase, 1, 0, 1, "reinitialization of decision phases"),
    (rephaseinit, 1000, 10, 100_000, "initial rephase interval"),
    (rephaseint, 1000, 10, 100_000, "base rephase interval"),
    (restart, 1, 0, 1, "enable restarts"),
    (restartint, RESTARTINT_DEFAULT, 1, 10_000, "base restart interval"),
    (restartmargin, 10, 0, 25, "fast/slow margin in percent"),
    (restartreusetrail, 1, 0, 1, "restarts tries to reuse trail"),
    // Not in kissat (bead SAT-playground-d96.14.1, src/roles.rs): count what
    // the search decides on, by the role a reading gives each variable
    // (the file named by SAT_ROLE_FILE).  It only reads the solver: the
    // search is the same with it on.
    (rolecount, 0, 0, 1, "count decisions by role (SAT_ROLE_FILE)"),
    // Not in kissat (2026-11-24, bead SAT-playground-d96.14.6): the roles
    // come from the solver's own free-choice reading (src/freeread.rs), not
    // from a role file: `choice`, `free`, `def`, `gate`, `helper`.  For the
    // count by role, and for the nudges of src/guide.rs, which then prefer
    // `choice`, `free` and the solver's own variables.  It does nothing
    // without `rolecount` or `guide`, and with it no role file and no
    // environment variable is read.
    (roleread, 0, 0, 1, "roles from the solver's own free-choice reading (no role file)"),
    (seed, 0, 0, i32::MAX, "random seed"),
    (shrink, 3, 0, 3, "learned clauses (1=bin,2=lrg,3=rec)"),
    (simplify, 1, 0, 1, "enable probing and elimination"),
    (smallclauses, 100_000, 0, i32::MAX, "small clauses limit"),
    (stable, STABLE_DEFAULT, 0, 2, "enable stable search mode"),
    (statistics, 0, 0, 1, "print complete statistics"),
    // Not in kissat: the structure pass (plan section 11, 2026-10-07; epic
    // SAT-playground-1v2). Each pass is its own switch. structsym and
    // structparity are on by default since 2026-10-10 (measured on the
    // 400 cells of 2025, 298 v 282, and once on the 2026 holdout, 212 v
    // 203, every answer checked), structcount since 2026-10-13 (309 v 306
    // with the parity pass's flip step, on 2025); the stock path has every
    // struct pass at 0. A promoted configuration is exactly the measured one:
    // structticks 1,000,000 K, structmore 2,000,000 K once a matrix is
    // verified, structcountticks 20,000 K for the counting pass alone.
    // the linear arithmetic pass (bead SAT-playground-skz.3, 2026-10-19):
    // on by default since 2026-10-20 (313 v 312 on 2025: the two multiplier
    // miters, no search changed elsewhere). structarithticks is its own
    // work limit, counted from where the earlier passes stopped, as
    // structcountticks is
    (structarith, 1, 0, 1, "structure pass: linear arithmetic (multiplier miters)"),
    (structarithticks, 20_000, 0, i32::MAX, "structure pass: arithmetic work limit (K)"),
    // two steps behind the arithmetic pass (bead SAT-playground-skz.28,
    // 2026-11-30): the un-fuse step takes apart a full adder that is really
    // two half adders in a row and runs the pass again (the 11 x 10
    // lec_mult checks); the Karatsuba step reads one side as the Karatsuba
    // multiplier of the lec_mult generator when the pass has declined
    // (src/structkara.rs). Both run within structarithticks. Both on by
    // default since 2026-12-04, the owner's call after the confirming run
    // (bead ayv.2; README "The confirming run"): on the 2025 and 2024
    // tracks at seeds 4 and 5 they gain the same four Karatsuba checks of
    // 2024 at both seeds and lose nothing, and every other formula keeps
    // its search. They act only inside the arithmetic pass, so the stock
    // kissat path (--structarith=0) is without them; its lists name
    // --structarithunfuse=0 and --structkara=0 all the same, for the tests
    // that turn the pass back on alone
    (structarithunfuse, 1, 0, 1, "structure pass: arithmetic, take apart two half adders read as one full adder"),
    // Not in kissat. An at-most-one constraint whose members all imply
    // the same clause gives an upper bound on their sum. Try to refute
    // the input by adding such bounds (src/structcancel.rs, d96.134).
    // 1 by default since 2026-12-28, the owner's call (bead
    // SAT-playground-d96.134.2, "Yes default on") after the run on the
    // clock (seeds 3 to 5, 1,800 s, the 35 formulas where the
    // cancellation or the column clauses of the tight sets act):
    // php12e12 and php14e14 refuted at 3 of 3 seeds with no conflict (the
    // default none), and on every other run that both answer the
    // default's search with the work higher by the pass's own (34,696
    // ticks in the middle where it finds nothing, 1,153,695 at the most;
    // to 2,000 conflicts on 782 formulas of 2021 to 2025, 0.29% of those
    // short runs' work, at its limit on 31). Every stock option list gives
    // --structcancel=0, and so does every helper solver's list
    (structcancel, 1, 0, 1, "structure pass: cancellation of sums over cliques"),
    (structcancelticks, 20_000, 0, i32::MAX, "structure pass: cancellation work limit (K)"),
    (structclauses, 10_000_000, 0, i32::MAX, "structure pass clause limit"),
    (structcount, 1, 0, 1, "structure pass: pigeonhole counting"),
    (structcountticks, 20_000, 0, i32::MAX, "structure pass: counting work limit (K)"),
    (structcsp, 0, 0, 1, "structure pass: CSP decoding"),
    // the counting pass, step two (bead SAT-playground-skz.6, 2026-10-31):
    // a count written as a decision diagram over at-most-one groups (the
    // rook cells). On by default since 2026-10-31, the owner's call after
    // the two-seed 400-cell run (322/325 and 324/325 off/on: the three
    // rook cells in seconds against timeouts, the same search on every
    // other cell both arms solve; the 2026 holdout not consulted).
    // structddticks is its own work limit, counted from where the earlier
    // passes stopped: the three rook proofs take 34-48M, so 100M leaves
    // room for a larger board
    (structdd, 1, 0, 1, "structure pass: decision-diagram counting"),
    (structddticks, 100_000, 0, i32::MAX, "structure pass: decision-diagram work limit (K)"),
    // the divider and square-root pass (bead SAT-playground-skz.23,
    // 2026-10-27): on by default since 2026-10-28, the owner's call after
    // the two-seed 400-cell run (319/321 and 321/323 off/on: div_miter_lec__2
    // solved on both seeds, the four other div and sqrt cells from minutes
    // to seconds, the same search on every other cell; the 2026 holdout not
    // consulted). structdivticks is its own work limit, counted from where
    // the earlier passes stopped; div_miter_lec__2's chain takes about 9G
    (structdiv, 1, 0, 1, "structure pass: divider and square-root miters"),
    // the pass's chain of row pairs asked of one solver under assumptions
    // (bead SAT-playground-lhf, 2026-11-18, the owner's "implement"): the
    // circuit is loaded once and what is learned on one pair serves the
    // next; 0 is a fresh solver for every pair, the chain as it was. On by
    // default: on the five 2025 cells the same pairs are proven (one more on
    // div_miter_lec__2, the compared bit's own), the pass takes 0.43 to 0.71
    // of the work, and every proof passes the gate
    (structdivassume, 1, 0, 1, "structure pass: the divider's pairs as questions to one solver"),
    (structdivticks, 50_000_000, 0, i32::MAX, "structure pass: divider work limit (K)"),
    // Not in kissat (bead SAT-playground-d96.123.1; src/structdouble.rs):
    // the double-counting pass. It reads one set of literals split two ways
    // into at-most-one constraints (the reading of the measuring tool of
    // log/weighgeneral-2026-12-24, round 2, ported step for step) and hands
    // the search "as many parts of the first split have a true literal as
    // parts of the second": a fresh variable for every part and a totalizer
    // over them, every clause derived in the stage's VeriPB proof; where the
    // parts fixed at the root break the identity, the empty clause. On by
    // default since 2026-12-26, the owner's call (bead
    // SAT-playground-d96.123.10, "1. On by default") after the full run on
    // the three tracks (bead d96.123.2, seed 0, 1,800 s): 1,032 of the
    // 1,169 entries solved against 1,023, the gain the eight weighing
    // formulas named before the run (over seeds 0 to 3 a model in 40 of 40
    // runs, without the pass 13 of 40); where it hands nothing the same
    // search on all 976 entries both arms solve, for 0.053% of the arm's
    // tick PAR-2 sum; on the 50 other entries where it hands clauses
    // another search, +2 -3. The stock path gives --structdouble=0, and so
    // does every helper solver's list. structdoubleclauses is its own
    // clause limit (nine of the ten weighing formulas with a model have 19
    // to 47 million clauses, past structclauses); past structclauses the
    // pass runs alone on the buffer. structdoubleticks is its own work
    // limit, counted from where the stage stands: 1.5 times the most the
    // pass reached on the 1,113 formulas of 2023 to 2025 that it reads (200
    // million ticks), so that it cuts none of them and the tool's own limit
    // is what ends a reading there.
    (structdouble, 1, 0, 1, "structure pass: the double-counting identity of two splits into at-most-one constraints"),
    (structdoubleclauses, 50_000_000, 0, i32::MAX, "structure pass: double-counting clause limit"),
    // Not in kissat (bead SAT-playground-d96.123.7): units the pass's clock
    // charges for a miss of its model of the cache (a direct-mapped cache
    // of 2^15 lines over the tables that loading and probing look at most,
    // src/structdouble.rs, CACHE_BITS), on the clock alone. 0, the default:
    // no model and no charge, the pass as before. With 8 a charged unit of
    // the pass takes at most 13.8 ns on the 188 formulas where it ran half a
    // second or more, where a unit took up to 61.3 ns without the model
    // (log/charge-2026-12-26, miss/read2.py).
    (structdoublemiss, 0, 0, 1_000_000, "structure pass: double-counting units a miss of its model of the cache (0: none)"),
    (structdoubleticks, 300_000, 0, i32::MAX, "structure pass: double-counting work limit (K)"),
    // the Karatsuba step behind the arithmetic pass (bead skz.28; see
    // structarithunfuse; on by default since 2026-12-04)
    // Not in kissat (bead SAT-playground-d96.31.6; src/structenum.rs): a
    // formula that is a circuit of small gates with at most structenumbits
    // free inputs is answered by trying every input value, 64 at a time.
    // Models only, each checked against the input. The reading (work limit
    // structenumreadticks) is in the structure pass; the enumeration (work
    // limit structenumticks) runs once the search has done structenumdelay
    // per cent of the work the enumeration is estimated to cost. On by
    // default since 2026-12-11, the owner's call (bead
    // SAT-playground-d96.31.15) after the run of the three tracks on the
    // clock with this step and the cutting-planes pass on (seed 0, 1,800 s:
    // 986 solved runs of 1,169 against 965): 22 models, every one checked,
    // 20 of them on runs the default left unsolved (the 17 Simon cipher
    // formulas of 2023, one of them a line of 2025 too, and two SHA-1
    // preimage formulas); the reading costs 4.3G ticks over 847 runs, and
    // the enumeration took its turn without a model in two runs. Every
    // stock option list gives --structenum=0 (with every other pass off the
    // stage would run for this step's reading alone).
    (structenum, 1, 0, 1, "structure pass: try every input value of a circuit with few inputs"),
    (structenumbits, 34, 1, 40, "structure pass: most inputs of such a circuit"),
    (structenumdelay, 100, 0, 100_000, "the enumeration starts after this share of its cost in search work (%)"),
    (structenumreadticks, 20_000, 0, i32::MAX, "structure pass: work limit of reading the circuit (K)"),
    (structenumticks, 8_000_000, 0, i32::MAX, "work limit of the enumeration (K)"),
    // Not in kissat. Since 2026-12-14 the enumeration also reads a
    // gate over 7 to 16 variables that is written as a relation, one clause
    // of all its variables for every value combination that is no row of
    // its table (src/structenum.rs, `look`). It acts only with structenum
    // on. A formula without such a group pays for a count of its clause
    // lengths and is read as without the option
    (structenumwide, 1, 0, 1, "structure pass: the input enumeration reads gates over 7 to 16 variables"),
    // Not in kissat. "Not both" clauses implied by unit propagation, for the
    // matching pass (bead SAT-playground-d96.47, 2026-12-21; src/structexcl.rs,
    // src/structmatch.rs `excl_work`): every literal of the matching pass's
    // rows is set true at the root and propagated over every clause but the
    // rows of three or more literals; every row literal that comes out false
    // gives a pair of the columns. The columns are then made from the file's
    // pairs and the implied ones, by the matching pass's rule and, when that
    // matching is not short, by the most neighbours among the open
    // candidates. A shortage is refuted with the implied pairs as rup lines
    // of the VeriPB proof, each derived again by propagation over the whole
    // input first. A step after the matching pass, on by default since
    // 2026-12-23, the owner's call after the run of the five steps (see
    // carddemandcover): 5 of the 21 gains, and where it finds nothing 18 ms
    // in the middle and 8.4 s at the most. structexclticks is its own work
    // limit, counted from where the earlier passes stopped. The stock path
    // gives --structexcl=0
    (structexcl, 1, 0, 1, "structure pass: the matching with exclusions implied by propagation"),
    // Not in kissat. The implied pairs' third cover (bead
    // SAT-playground-d96.134.4, 2026-12-30; src/structmatch.rs
    // `cover_cliques`): when the first cover's matching leaves no row out, a
    // clique is grown from every row literal that is not failed (the seed),
    // taking the seed's partners in the order of how many partners they
    // share with it, each one that excludes every member so far; the
    // cliques are taken largest first as the columns, before the second
    // cover. It has a room of its own, structexclcliqueticks, on top of the step's:
    // after it the step has the room it had, moved on by what the cover
    // did, and at its own limit the step goes on without it. Of cliques of
    // one size, the one whose members have the fewest partners in all
    // comes first, then the one grown first. 1 by default since
    // 2026-12-30, the owner's call (bead SAT-playground-d96.134.6, "On by
    // default") after the run on the clock (seeds 7 to 9, 1,800 s, the 24
    // formulas where the cover finds a short matching): satch2ways17w,
    // 18u, 18wu and 19u refuted at 3 of 3 seeds in 3.9 to 5.1 s with no
    // conflict (the default none), and where it finds nothing it hands
    // nothing (to 2,000 conflicts, the default's search on 968 of the 972
    // formulas of 2021 to 2025 where it ran and found nothing, the work
    // higher by its own; 0.020% of the default's tick PAR-2 sum on the
    // five years, 6 ms in the middle, 2.2 s at the most). Every stock
    // option list gives --structexclclique=0, and so does every helper
    // solver's list
    (structexclclique, 1, 0, 1, "structure pass: the implied pairs' third cover, the largest cliques first"),
    (structexclcliqueticks, 100_000, 0, i32::MAX, "structure pass: the implied pairs' third cover's work limit (K)"),
    (structexclticks, 20_000, 0, i32::MAX, "structure pass: implied-pairs work limit (K)"),
    (structkara, 1, 0, 1, "structure pass: a Karatsuba side for the arithmetic pass"),
    // the matching pass (bead SAT-playground-d96.24, 2026-12-06,
    // src/structmatch.rs): every clause whose literals all have a "not both"
    // partner is a row, the rows' literals are covered by groups that
    // exclude each other, and one matching of rows to groups is tested; when
    // it is short the formula is refuted with a VeriPB proof. On by default
    // since 2026-12-07, the owner's call (bead SAT-playground-d96.27) after
    // the measurement on the three tracks: it refutes 15 formulas the
    // default left unsolved (the 13 interval-matching formulas of 2023, two
    // worker formulas of 2024), every proof through the gate, and where it
    // refutes nothing the search is the same. Every stock option list gives
    // --structmatch=0 (with every other pass off the stage would run for
    // this pass alone). structmatchticks is its own work limit, counted
    // from where the earlier passes stopped
    (structmatch, 1, 0, 1, "structure pass: one matching of rows to at-most-one groups"),
    // Not in kissat. The column clauses of a tight set and the units they
    // imply (bead SAT-playground-d96.134, 2026-12-28, src/structmatch.rs
    // `lift`): each column of a tight set holds a true literal of the set's
    // rows in every model, so the clause of those literals holds (a column
    // clause); a literal that each of them implies by a two-literal clause
    // of the file is true (a unit), and so is a column's one literal of the
    // set. Once such a unit was handed, a later round reads the formula
    // shortened by unit propagation from every unit known, and a matching
    // there that leaves a row out refutes the formula, every shortened
    // clause it uses derived first in the VeriPB proof. structmatchlift 1
    // hands the column clauses and the units, 2 the units alone; it acts
    // only on the tight sets of structmatchtight 1 or 2. 2 by default since
    // 2026-12-28, the owner's call (bead SAT-playground-d96.134.2, "Yes
    // default on") after the run on the clock (seeds 3 to 5, 1,800 s, the
    // 35 formulas where the cancellation or this step acts): rphp_p90_r90,
    // _p95_r95 and _p105_r105 refuted at 3 of 3 seeds with no conflict (the
    // default none), and on every other run that both answer the default's
    // search with the work higher by the step's own. 1 stays an experiment
    // (its column clauses move the search on four formulas solved either
    // way). Every stock option list gives --structmatchlift=0, and so does
    // every helper solver's list. structmatchliftticks is the step's
    // own work limit: every piece of it on a tight set, and from the first
    // read of the shortened formula on all of the tight sets' work, counted
    // from where its first piece begins (60,000K: on rphp_p105_r105, the
    // largest target, the step takes 17.6M ticks, and the tight sets' own
    // 20,000K would not leave room for it beside their 15.3M)
    (structmatchlift, 2, 0, 2, "structure pass: matching, tight sets: column clauses and their units (0 off, 1 hand both, 2 the units alone)"),
    (structmatchliftticks, 60_000, 0, i32::MAX, "structure pass: matching, tight sets: work limit of the column clauses and their units (K)"),
    (structmatchticks, 20_000, 0, i32::MAX, "structure pass: matching work limit (K)"),
    // a tight Hall set in the matching pass (bead SAT-playground-d96.52,
    // 2026-12-26, src/structmatch.rs `tight`): where the matching leaves no
    // row out, the rows that no alternating path from a free column reaches
    // lie in as many columns as there are of them, so each of those rows has
    // exactly one true literal and each of those columns its one true
    // literal in one of those rows. structmatchtight 1 hands the search the
    // two-literal clauses inside the rows of a round with no free column
    // ("not both of these two literals of one row"), 2 also those of every
    // other tight set and the units of the columns' other literals; each
    // with its VeriPB lines. After a round that handed clauses the next one
    // reads the clauses that no round took as rows (structmatchtightrounds
    // rounds at the most; a round that hands nothing ends them), and
    // structmatchtightticks is the extension's own work limit, counted from
    // where the pass's matching ended. 1 by default since 2026-12-27, the
    // owner's call (bead SAT-playground-d96.52.1, "Ok let's on by default")
    // after the run on the clock (seeds 0 to 2, 1,800 s, the 29 formulas of
    // the three tracks where it hands clauses): the model of
    // sgen3-n260-s62321009-sat at 3 of 3 seeds (the default none),
    // sgen1-sat-180-100 in 0.8 to 2.0 s for 168 to 1,265 s, the same search
    // on the other 26 in 78 of 78 runs; where it hands nothing the same
    // search with the work higher by its own, 0.0067% of the default's tick
    // PAR-2 sum. 2 stays an experiment. Every stock option list gives
    // --structmatchtight=0, and so does every helper solver's list
    (structmatchtight, 1, 0, 2, "structure pass: matching, clauses of tight sets (0 off, 1 exact rounds, 2 every tight set)"),
    (structmatchtightrounds, 4, 1, 1000, "structure pass: matching, tight-set rounds at most"),
    (structmatchtightticks, 20_000, 0, i32::MAX, "structure pass: matching, tight-set work limit (K)"),
    (structmore, 2_000_000, 0, i32::MAX, "structure pass work limit (K) after a find"),
    // the number pass (epic SAT-playground-d96.9, bead d96.9.4,
    // src/structnum.rs): numbers stored as sorted bits; a count over them
    // only gives the bits back, and the pass adds the two-literal clauses
    // that say so. Off by default: measured first, and nothing of the epic
    // goes on without the owner's word (bead d96.9.7). structnumticks is
    // its own work limit, counted from where the earlier passes stopped
    (structnum, 0, 0, 1, "structure pass: numbers stored as sorted bits"),
    (structnumticks, 2_000_000, 0, i32::MAX, "structure pass: number work limit (K)"),
    // the pairing pass (bead SAT-playground-d96.17, 2026-12-02,
    // src/structpair.rs): groups "exactly one of these" read off the formula
    // by unit propagation alone; when some of them use every variable an
    // even number of times and ask for an odd number of ones, the formula is
    // refuted with a VeriPB proof. On by default since 2026-12-05, the
    // owner's call after the run on both tracks (bead d96.17.1, seed 4,
    // 1,800 s): 343 solved against 341 on the 400 formulas of 2025 and 320
    // against 320 on the 381 of 2024; it refutes the ten weighing formulas
    // of 2025 in 1.0 to 5.7 s (one of them the search does not get), and
    // every other formula keeps its search and pays the looking (0.18% and
    // 0.10% of the work; a formula where the pass reaches its limit loses
    // 2 to 8 s). The stock path gives --structpair=0. structpairticks is
    // its own work limit, counted from where the earlier passes stopped
    (structpair, 1, 0, 1, "structure pass: pairs and an odd count"),
    (structpairticks, 100_000, 0, i32::MAX, "structure pass: pairing work limit (K)"),
    (structparity, 1, 0, 1, "structure pass: XOR systems"),
    // Not in kissat (bead SAT-playground-dhs.1, the owner's request of
    // 2026-12-19; src/structparts.rs): the parts pass, on by default since
    // 2026-12-20, the owner's call (bead dhs.5) after its run on the clock
    // beside the default (15 solved against 10 on the 15 formulas of its
    // shape) and its census of the three tracks (where it answers nothing,
    // the same search with the work higher by its own; 0.25 s in the
    // middle where it runs). The stock path gives --structparts=0. Where
    // the formula is one recovered cardinality constraint ("at least need of
    // these literals") over literals whose other clauses fall into two or
    // more parts that share no variable, a helper solver is asked about each
    // part alone how many of its counted literals can be true at most. When
    // the answers add up to less than the constraint needs, the formula is
    // refuted, with the helper's runs in the stage's VeriPB proof; when the
    // parts' models can be put together into a model of the whole formula,
    // that model is answered after a check against every clause. In every
    // other case it derives nothing. structpartsticks is its own work limit;
    // structpartsreadticks is the limit of a second reading of the
    // constraints, made for this pass alone and only where the count
    // reader's own limit (cardreadticks) ended its reading early (0: no
    // second reading).
    (structparts, 1, 0, 1, "structure pass: a cardinality constraint over separate parts, bounded part by part"),
    // Not in kissat (bead SAT-playground-d96.48, 2026-12-21; src/structparts.rs,
    // `cut_part`, `solve_cut`): the split bound, an extension of the parts
    // pass; on by default since 2026-12-23, the owner's call after the run of
    // the five steps (see carddemandcover): 1 of the 21 gains
    // (1-ZC-512-K-67), and its whole limit, 8 to 10 minutes, on five
    // formulas that neither arm solved. The stock path gives
    // --structpartscut=0.
    // Where the parts pass finds the constraint's literals in one part (or in
    // a part that holds most of the formula), that part is cut along the
    // layers of a breadth-first search over its variables: the clauses that
    // cross the layer boundary with the fewest of them for the counted
    // literals it separates are left out, and each side is bounded by the
    // helper as a part is. Leaving clauses out only adds models, so the
    // sides' bounds still add up to a bound for the whole formula. A
    // refutation's proof is in two files: the counters and the sum in the
    // stage's VeriPB file, the helper's lines in the DRAT proof (CONVENTIONS,
    // "The split bound"). structpartscutticks is its own work limit,
    // counted from where the parts pass stood when the cut was taken: 60G
    // since 2026-12-24 (30G before), the owner's call with structpartsequiv
    // (bead SAT-playground-d96.122, "D4 - ON by default both").
    // 1-ZC-512-K-67 needs about 15G for its harder question (a question
    // gets three quarters of what is left); with the input literal counted,
    // the questions about the two halves of 1-ZC-512-K-65 need 40.8G, which
    // 30G did not hold. On formulas whose bound needs a question the helper
    // does not answer the limit is what the step costs: 18 to 20 minutes on
    // four 1-ZC formulas that stay unsolved, where 30G cost 9 to 10.
    (structpartscut, 1, 0, 1, "structure pass: parts, the split bound across a small breadth-first cut"),
    (structpartscutticks, 60_000_000, 0, i32::MAX, "structure pass: parts, work limit of the split bound (K)"),
    // Not in kissat (bead SAT-playground-d96.94, 2026-12-23; src/structparts.rs,
    // `equal_inputs`, `write_swaps`): on by default since 2026-12-24, the
    // owner's call (bead SAT-playground-d96.122, "D4 - ON by default both":
    // this option and the split bound's limit at 60G; with both,
    // 1-ZC-512-K-65 of the 2024 track is refuted in 933 to 946 s and
    // 1-ZC-512-K-67 in 168 to 186 s for 386 to 411 s). The stock path has
    // --structparts=0 and gives --structpartsequiv=0. A recovered cardinality
    // constraint can count a literal of its own encoding where the formula
    // has an input literal equal to it: on the 1-ZC files the reader returns
    // "at least K of x2..x512 and -x513", and x513, the first state of the
    // file's counter, is "x1 is false". The parts pass then finds -x513 in no
    // clause of a part, counts it as true and leaves x1's clauses out with the
    // encoding, which costs its bound one unit. With the option, for a set of
    // counted literals that was not the shape, the pass looks for an input
    // literal x that such a literal l implies (and that implies l, when the
    // constraint over the negated literals is used too), by one clause of
    // two literals or a chain of two, and counts x in l's place; the
    // constraint over the exchanged literals is a line of the stage's proof
    // (the link by `rup`, one `pol` step). The count reader's result is not
    // changed: the exchange is the parts pass's own. When the set with the
    // literals exchanged gives no cut, the exchange is undone and the set as
    // read is tried. structpartsequivticks is the option's own work limit
    // (two scans of the formula at the most, and the look for a cut on an
    // exchanged set that is undone); what it charges is given to the pass
    // on top of its own limit, so that where no literal stays exchanged the
    // pass does what it does without the option. 400M ticks: on the two
    // 1-ZC-1024 files (6.6M clauses) the scans take 41M and the look for a
    // cut on the exchanged set did not fit the rest of 100M, so the
    // exchange was found there and then undone (2026-12-24).
    (structpartsequiv, 1, 0, 1, "structure pass: parts, an input literal counted in place of an equal literal of the encoding"),
    (structpartsequivticks, 400_000, 0, i32::MAX, "structure pass: parts, work limit of the exchange of equal input literals (K)"),
    (structpartsreadticks, 400_000, 0, i32::MAX, "structure pass: parts, work limit of its own reading of constraints (K)"),
    (structpartsticks, 1_000_000, 0, i32::MAX, "structure pass: parts work limit (K)"),
    // Not in kissat (bead SAT-playground-d96.31.3; src/structplanes.rs): the
    // cutting-planes engine (src/cuts.rs) run in a helper solver before the
    // search, under a conflict limit and a work limit, its whole run written
    // into the stage's VeriPB proof. It derives nothing unless it refutes
    // the formula. On by default since 2026-12-11, the owner's call (bead
    // SAT-playground-d96.31.15) after the run of the three tracks on the
    // clock with this pass and the input enumeration on (seed 0, 1,800 s:
    // 986 solved runs of 1,169 against 965): 11 refutations and 26 models,
    // every one confirmed, two refutations on runs the default left
    // unsolved; where a cardinality constraint is recovered and nothing is
    // found (583 runs) it costs about 0.06% of the work, and where none is
    // recovered, nothing. Every stock option list gives --structplanes=0
    // (with every other pass off the stage would run for this pass alone).
    // The work limit of 30M, of which the
    // helper's search gets three quarters: on the 1,169 formulas of the three
    // tracks (2026-12-09, with a limit of 100M) every answer of the pass
    // that the default lacks or takes minutes for needed at most 11.5M of
    // search and 0.8M of proof (php18-mixed-15percent-blocked), and half of
    // the formulas run into whatever limit there is.
    (structplanes, 1, 0, 1, "structure pass: a short search with cutting-planes conflict analysis"),
    (structplanesconflicts, 20_000, 1, i32::MAX, "structure pass: cutting-planes search conflict limit"),
    (structplanesticks, 30_000, 0, i32::MAX, "structure pass: cutting-planes search work limit (K)"),
    // the point step (bead SAT-playground-1v2.3.4, 2026-11-05): the lines
    // between interchangeable points (the Ramsey cells) get one lex-leader
    // chain per swap of neighbouring points, proved by dominance; after
    // Satsuma 1.4's Johnson step. On by default since 2026-11-06, the
    // owner's call after the two-seed 400-cell run (330/335 and 329/336
    // off/on: the six ramsey cells on both seeds, the same search on every
    // other cell both arms solve; the 2026 holdout not consulted).
    // structpointsticks is its own work limit, counted from where the
    // earlier passes stopped
    (structpoints, 1, 0, 1, "structure pass: point symmetry, lex-leader chains"),
    (structpointsticks, 1_000_000, 0, i32::MAX, "structure pass: point step work limit (K)"),
    // Not in kissat (beads SAT-playground-d96.76 and d96.77, 2026-12-23;
    // src/structrelax.rs): rows of relaxed constraints under a budget. A
    // relaxation literal b has the clauses (b x y) and (b -x -y): x and y
    // differ unless b. The pass reads the relaxation literals that are the
    // inputs of a cardinality network ending in a unit clause (the budget:
    // at most k of them are true), joins their pairs into chains of
    // variables, cuts the chains into rows, and finds by unit propagation
    // which rows cannot both go without a relaxation. That gives a lower
    // bound on the true relaxation literals; when it is above the budget the
    // formula is refuted, with no search, by a cutting-planes derivation in
    // the stage's VeriPB proof. On by default since 2026-12-24, the owner's
    // call (bead SAT-playground-d96.122, "D2 - ON") after the runs of beads
    // d96.76 and d96.77: Break_unsat_14_23, _16_27 and _18_31 of the 2024
    // track refuted in 2 to 4 s at 3 of 3 seeds where the default has no
    // answer, and where the pass finds nothing (995 formulas) 9,336 ticks
    // in the middle and 9.26M at the most. The stock path gives
    // --structrelax=0. structrelaxticks is its own work limit,
    // counted from where the earlier passes stopped. structrelaxtight says
    // what the pass hands to the search when the budget equals the bound
    // (then nothing is refuted, and every sum of the argument holds with
    // nothing to spare): 0 nothing; 1 unit clauses and two-literal clauses
    // over the formula's own variables (a relaxation literal in no row is
    // false; no two relaxation literals of one row are true); 2 the same,
    // and the pattern variables as variables of the search, with their
    // definitions, the rows' clauses, the exclusions, and "one pattern of
    // every set is true". 0 by default: the pass alone then changes a run
    // only where it refutes, and what it hands the search is a second
    // decision, with its own measurement
    (structrelax, 1, 0, 1, "structure pass: rows of relaxed constraints under a budget"),
    (structrelaxticks, 50_000, 0, i32::MAX, "structure pass: relaxed rows work limit (K)"),
    (structrelaxtight, 0, 0, 2, "structure pass: relaxed rows, budget equal to the bound (0 nothing, 1 units and pairs, 2 patterns too)"),
    // the sorter pass (bead SAT-playground-skz.22, 2026-10-26): on by
    // default since 2026-10-27, the owner's call after the two-seed
    // 400-cell run (317/316 and 318/320 off/on: the two BubbleVsPancakeSort
    // timeouts refuted on both seeds, the same search on every other cell;
    // the 2026 holdout not consulted). structsortticks is its own work
    // limit, counted from where the earlier passes stopped
    (structsort, 1, 0, 1, "structure pass: sorter miters"),
    (structsortticks, 2_000_000, 0, i32::MAX, "structure pass: sorter work limit (K)"),
    (structsym, 1, 0, 1, "structure pass: symmetry fixing"),
    (structsymext, 0, 0, 1, "structure pass: external symmetry tool"),
    // Not in kissat (bead SAT-playground-d96.31.10; src/structsym.rs, `Lex`):
    // the symmetry pass's lex-leader mode. The unit fixings come first; where
    // the next fixing would derive a longer clause, or nothing transports
    // while matrices are left, the pass writes one lex-leader chain per pair
    // of neighbouring rows instead, proved by VeriPB's dominance rule, and
    // ends. Off by default: the owner's call. structsymlexvars is the most
    // variables its one order may cover
    (structsymlex, 0, 0, 1, "structure pass: symmetry, lex-leader chains between neighbouring rows"),
    (structsymlexvars, 1024, 2, 4_096, "structure pass: symmetry, most variables of the lex-leader order"),
    // Not in kissat (bead SAT-playground-d96.53, 2026-12-23;
    // src/structtensor.rs): the tensor pass. A formula that says "this
    // constant tensor over GF(2) is a sum of t rank-one tensors" (products
    // of three variables under XOR sums) is read back by meaning; where a
    // flattening of the tensor has t + 1 linearly independent columns, the
    // equations of those columns have no model, and a helper solver is
    // asked to refute them alone. On by default since 2026-12-24, the
    // owner's call (bead SAT-playground-d96.122, "D3 - ON (a)": as built,
    // with the limits below): Nb44T6 of the 2024 track and Nb54T6 of 2025
    // refuted in 19 to 22 s at 3 of 3 seeds where the default has no
    // answer, and no work on 1,022 of the 1,146 formulas. The stock path
    // gives --structtensor=0. structtensorclauses is its own clause limit, as the
    // weighing pass has one (one of the two formulas it was built for has
    // 12.5 million clauses, past structclauses); structtensorticks its own
    // work limit, counted from where the stage stands (the two formulas
    // took 938,315 K to 1,067,821 K at seeds 0 to 2)
    (structtensor, 1, 0, 1, "structure pass: a rank bound for a sum of rank-one tensors"),
    (structtensorclauses, 50_000_000, 0, i32::MAX, "structure pass: tensor rank clause limit"),
    (structtensorticks, 5_000_000, 0, i32::MAX, "structure pass: tensor rank work limit (K)"),
    (structticks, 1_000_000, 0, i32::MAX, "structure pass work limit (K)"),
    // the weighing-puzzle pass (bead SAT-playground-d96.7, 2026-11-30,
    // src/structweigh.rs): the `oddball` formulas read back as the puzzle
    // they are, a model built from rows and signs and checked against every
    // input clause. Off by default: the owner decides what goes on.
    // structweighclauses is its own clause limit, as the free-choice
    // reading has one (the formulas have 19 to 47 million clauses, past
    // structclauses); structweighticks its own work limit, counted from
    // where the stage stands (the largest formula takes about 37,000 K)
    (structweigh, 0, 0, 1, "structure pass: the weighing puzzle, a model built"),
    (structweighclauses, 50_000_000, 0, i32::MAX, "structure pass: weighing puzzle clause limit"),
    (structweighticks, 200_000, 0, i32::MAX, "structure pass: weighing puzzle work limit (K)"),
    (substitute, 1, 0, 1, "equivalent literal substitution"),
    (substituteeffort, 10, 1, 1000, "effort in per mille"),
    (substituterounds, 2, 1, 100, "maximum substitution rounds"),
    (subsumeclslim, 1000, 1, i32::MAX, "subsumption clause size limit"),
    (subsumeocclim, 1000, 0, i32::MAX, "subsumption occurrence limit"),
    (sweep, 1, 0, 1, "enable SAT sweeping"),
    (sweepclauses, 1024, 0, i32::MAX, "environment clauses"),
    (sweepcomplete, 0, 0, 1, "run SAT sweeping until completion"),
    (sweepdepth, 2, 0, i32::MAX, "environment depth"),
    (sweepeffort, 100, 0, 10_000, "effort in per mille"),
    (sweepfliprounds, 1, 0, i32::MAX, "flipping rounds"),
    (sweepmaxclauses, 32_768, 2, i32::MAX, "maximum environment clauses"),
    (sweepmaxdepth, 3, 1, i32::MAX, "maximum environment depth"),
    (sweepmaxvars, 8192, 2, i32::MAX, "maximum environment variables"),
    (sweeprand, 0, 0, 1, "randomize sweeping environment"),
    (sweepvars, 256, 0, i32::MAX, "environment variables"),
    (target, TARGET_DEFAULT, 0, 2, "target phases (1=stable,2=focused)"),
    (tier1, 2, 1, 100, "learned clause tier one glue limit"),
    (tier1relative, 500, 0, 1000, "relative tier one glue limit"),
    (tier2, 6, 1, 1000, "learned clause tier two glue limit"),
    (tier2relative, 900, 0, 1000, "relative tier two glue limit"),
    (transitive, 1, 0, 1, "transitive reduction of binary clauses"),
    (transitiveeffort, 20, 0, 2000, "effort in per mille"),
    (transitivekeep, 1, 0, 1, "keep transitivity candidates"),
    (tumble, 1, 0, 1, "tumbled external indices order"),
    (verbose, 0, 0, 3, "verbosity level"),
    // Not in kissat (bead SAT-playground-m6x, src/proofmerge.rs): the proof
    // file holds one VeriPB proof, as the SAT Competition's VeriPB check
    // reads it (`veripb -u --cnf --elaborate`, then `cake_pb_cnf`); the
    // search's DRAT goes to PROOF.drat and is merged in at an UNSAT answer.
    // Off: the proof is DRAT for the input plus the stage's derived clauses,
    // with the stage's VeriPB proof and those clauses beside it
    (veripb, 0, 0, 1, "write the proof as one VeriPB proof (the SAT Competition's check)"),
    (vivify, 1, 0, 1, "vivify clauses"),
    (vivifyeffort, 100, 0, 1000, "effort in per mille"),
    (vivifyfocusedtiers, 1, 0, 1, "use focused tier limits"),
    (vivifyirr, 3, 0, 100, "relative irredundant effort"),
    (vivifysort, 1, 0, 1, "sort vivification candidates"),
    (vivifytier1, 3, 0, 100, "relative tier1 effort"),
    (vivifytier2, 3, 0, 100, "relative tier2 effort"),
    (vivifytier3, 1, 0, 100, "relative tier3 effort"),
    (walkeffort, 50, 0, 1_000_000, "effort in per mille"),
    (walkinitially, 0, 0, 1, "initial local search"),
    // Not in kissat (2026-10-13): local search may use this share of the
    // work clock (per mille; 0 is kissat's own limit alone), and a walk
    // ends when it has gone walkstall times as long as it took to reach
    // its best assignment without a better one (0: never).
    (walkshare, 0, 0, 1000, "local search share of the work (per mille)"),
    (walkstall, 0, 0, 1_000_000, "end a walk after this multiple without a new minimum"),
    (warmup, 1, 0, 1, "initialize phases by unit propagation"),
}

impl Options {
    /// C: `TIER1RELATIVE` — `GET_OPTION (tier1relative) / 1000.0`.
    #[inline]
    pub fn tier1_relative(&self) -> f64 {
        self.tier1relative as f64 / 1000.0
    }

    /// C: `TIER2RELATIVE` — `GET_OPTION (tier2relative) / 1000.0`.
    #[inline]
    pub fn tier2_relative(&self) -> f64 {
        self.tier2relative as f64 / 1000.0
    }
}

/// C: `GET1K_OPTION (NAME)` — `((int64_t) 1000) * GET_OPTION (NAME)`.
/// Call as `get1k_option (solver.options.name)`.
#[inline]
pub fn get1k_option(value: i32) -> i64 {
    1000i64 * value as i64
}

/// C: `kissat_init_options` (the runtime table checks are debug-only).
pub fn init_options(options: &mut Options) {
    *options = Options::default();
}

/// C: `kissat_options_has` — binary search over the sorted table, identical
/// probe sequence.
pub fn options_has(name: &str) -> Option<&'static OptionEntry> {
    let table = OPTION_TABLE;
    let mut l: usize = 0;
    let mut r: usize = table.len();
    while l + 1 < r {
        let m = l + (r - l) / 2;
        let o = &table[m];
        use core::cmp::Ordering;
        match name.cmp(o.name) {
            Ordering::Less => r = m,
            Ordering::Greater => l = m,
            Ordering::Equal => return Some(o),
        }
    }
    let o = &table[l];
    if o.name == name {
        Some(o)
    } else {
        None
    }
}

/// C: `kissat_options_get` — 0 for unknown names.
pub fn options_get(options: &Options, name: &str) -> i32 {
    match options_has(name) {
        Some(o) => options.value_by_name(o.name).unwrap(),
        None => 0,
    }
}

/// C: `kissat_options_set_opt` — clamps to `[low, high]`, returns the
/// PREVIOUS value (unchanged value short-circuits).
pub fn options_set_opt(options: &mut Options, o: &OptionEntry, mut value: i32) -> i32 {
    let p = options
        .value_mut_by_name(o.name)
        .expect("entry from OPTION_TABLE");
    let res = *p;
    if value == res {
        return res;
    }
    if value < o.low {
        value = o.low;
    }
    if value > o.high {
        value = o.high;
    }
    *p = value;
    res
}

/// C: `kissat_options_set` — 0 for unknown names, else `options_set_opt`.
/// (`kissat_set_option` in internal.c is a thin wrapper over this.)
pub fn options_set(options: &mut Options, name: &str, value: i32) -> i32 {
    match options_has(name) {
        Some(o) => options_set_opt(options, o, value),
        None => 0,
    }
}

fn peek_ch(b: &[u8], pos: usize) -> u8 {
    if pos < b.len() {
        b[pos]
    } else {
        0
    }
}

fn next_ch(b: &[u8], pos: &mut usize) -> u8 {
    let ch = peek_ch(b, *pos);
    *pos += 1;
    ch
}

/// C: `kissat_parse_option_value` — accepts `true`, `false`, decimal integers
/// with optional leading `-`, `<mantissa>e<digit>` (one exponent digit unless
/// the mantissa is 0) and `<base>^<exp>` (at most two exponent digits) forms,
/// with exact overflow rejection against `-(unsigned) INT_MIN`.
pub fn parse_option_value(val_str: &str) -> Option<i32> {
    if val_str == "true" {
        return Some(1);
    }
    if val_str == "false" {
        return Some(0);
    }
    let b = val_str.as_bytes();
    let mut pos: usize = 0;
    let mut sign: i32 = 1;
    let mut ch = next_ch(b, &mut pos);
    if ch == b'-' {
        sign = -1;
        ch = next_ch(b, &mut pos);
    }
    if !ch.is_ascii_digit() {
        // at least one digit
        return None;
    }
    const MAX: u32 = 2147483648; // C: -(unsigned) INT_MIN
    let mut res: u32 = (ch - b'0') as u32;
    loop {
        ch = next_ch(b, &mut pos);
        if !ch.is_ascii_digit() {
            break;
        }
        if MAX / 10 < res {
            return None;
        }
        res *= 10;
        let digit = (ch - b'0') as u32;
        if MAX - digit < res {
            return None;
        }
        res += digit;
        if res == 0 {
            return None; // invalid '00'
        }
    }
    if ch == b'e' {
        // parse '13e5' etc.
        ch = next_ch(b, &mut pos);
        if !ch.is_ascii_digit() {
            // at least one digit
            return None;
        }
        if res != 0 {
            if peek_ch(b, pos) != 0 {
                // exactly one digit
                return None;
            }
            let digit = (ch - b'0') as u32;
            for _ in 0..digit {
                if MAX / 10 < res {
                    return None;
                }
                res *= 10;
            }
        } else {
            // parse '0e123123123' etc.
            loop {
                ch = next_ch(b, &mut pos);
                if !ch.is_ascii_digit() {
                    break;
                }
            }
            if ch != 0 {
                return None;
            }
        }
    } else if ch == b'^' {
        // parse '2^11' etc.
        let base = res;
        ch = next_ch(b, &mut pos);
        if !ch.is_ascii_digit() {
            // at least one digit
            return None;
        }
        let mut exp: u32 = (ch - b'0') as u32;
        if base < 2 {
            // parse '0^123123123' etc.
            loop {
                ch = next_ch(b, &mut pos);
                if !ch.is_ascii_digit() {
                    break;
                }
            }
            if ch != 0 {
                return None;
            }
        } else {
            ch = next_ch(b, &mut pos);
            if ch.is_ascii_digit() {
                // parse '2^30' etc.
                if peek_ch(b, pos) != 0 {
                    // at most two digits
                    return None;
                }
                exp *= 10;
                let digit = (ch - b'0') as u32;
                exp += digit;
                if exp == 0 {
                    // '2^00' invalid
                    return None;
                }
            } else if ch != 0 {
                return None;
            }
        }
        if exp != 0 {
            for _ in 1..exp {
                // PORT NOTE: for base == 0 with exp >= 2 (e.g. '0^25') the C
                // code computes `max / base` with base 0 — an integer divide
                // by zero (SIGFPE on the reference build). Rust panics on the
                // same inputs; the quirk is preserved, not fixed.
                if MAX / base < res {
                    return None;
                }
                res *= base;
            }
        } else if base != 0 {
            res = 1; // parse '3^0'
        } else {
            return None; // '0^0' invalid
        }
    } else if ch != 0 {
        return None;
    }
    debug_assert!(res <= MAX);
    if sign > 0 && res == MAX {
        return None;
    }
    // C: `res *= sign` on an unsigned, then implicit conversion to int —
    // two's-complement negation; `-2147483648` maps to INT_MIN.
    Some(if sign < 0 {
        res.wrapping_neg() as i32
    } else {
        res as i32
    })
}

/// C: `kissat_parse_option_name` — matches `--<name>=<val>` (returning the
/// value substring) or `--no-<name>` (returning `"0"`); anything else is None.
pub fn parse_option_name<'a>(arg: &'a str, name: &str) -> Option<&'a str> {
    let a = arg.as_bytes();
    if a.len() < 2 || a[0] != b'-' || a[1] != b'-' {
        return None;
    }
    let rest = &arg[2..];
    if rest.as_bytes().starts_with(b"no-") {
        return if &rest[3..] == name { Some("0") } else { None };
    }
    let tail = rest.strip_prefix(name)?;
    let tb = tail.as_bytes();
    if tb.first() != Some(&b'=') {
        return None;
    }
    Some(&tail[1..])
}

/// C: `kissat_options_parse_arg` — validates `--<name>`, `--no-<name>`, and
/// `--<name>=<value>` against the option table. Returns `(name, value)`.
/// Unlike `options_set_opt` (which clamps), an explicit `=<value>` outside
/// `[low, high]` is REJECTED; bare `--<name>` requires `high >= 1` and
/// `--no-<name>` requires `low <= 0`.
pub fn options_parse_arg(arg: &str) -> Option<(&str, i32)> {
    let a = arg.as_bytes();
    if a.len() < 2 || a[0] != b'-' || a[1] != b'-' {
        return None;
    }
    let rest = &arg[2..];
    if let Some(eq) = rest.find('=') {
        let name = &rest[..eq];
        if name.len() >= OPTIONS_MAX_NAME_BUFFER_SIZE {
            return None;
        }
        let o = options_has(name)?;
        let value = parse_option_value(&rest[eq + 1..])?;
        if value < o.low || value > o.high {
            return None;
        }
        Some((name, value))
    } else if rest.as_bytes().starts_with(b"no-") {
        let name = &rest[3..];
        let o = options_has(name)?;
        if o.low > 0 {
            return None;
        }
        Some((name, 0))
    } else {
        let o = options_has(rest)?;
        if o.high < 1 {
            return None;
        }
        Some((rest, 1))
    }
}

// --- printing (usage / fuzzing lists), local port of the format.c pieces ---

/// C: `format_count` (format.c) — powers of two >= 128 print as `2^N`,
/// multiples of 1000 print as `<m>e<z>` with ALL trailing zeros stripped.
fn format_count(w: u64) -> String {
    if w >= 128 && (w & (w - 1)) == 0 {
        let mut l: u32 = 0;
        while (1u64 << l) != w {
            l += 1;
        }
        format!("2^{}", l)
    } else if w >= 1000 && w % 1000 == 0 {
        let mut w = w;
        let mut l: u32 = 0;
        while w % 10 == 0 {
            w /= 10;
            l += 1;
        }
        format!("{}e{}", w, l)
    } else {
        format!("{}", w)
    }
}

/// C: `kissat_format_value` (format.c).
fn format_value(boolean: bool, value: i32) -> String {
    if boolean && value != 0 {
        return "true".to_string();
    }
    if boolean {
        return "false".to_string();
    }
    if value == i32::MAX {
        return "INT_MAX".to_string();
    }
    if value == i32::MIN {
        return "INT_MIN".to_string();
    }
    if value < 0 {
        format!("-{}", format_count(value.unsigned_abs() as u64))
    } else {
        format_count(value as u64)
    }
}

/// C: `FORMAT_OPTION_LIMIT` — INT_MIN/INT_MAX limits print as `.`.
fn format_option_limit(value: i32) -> String {
    if value == i32::MIN || value == i32::MAX {
        ".".to_string()
    } else {
        format_value(false, value)
    }
}

/// C: `kissat_options_usage` — one `  --name=<range>  description [default]`
/// line per option (via `kissat_printf_usage`, `"  %-26s "` field).
pub fn options_usage() {
    for o in OPTION_TABLE {
        let b = o.low == 0 && o.high == 1;
        let buffer = if b {
            format!("--{}=<bool>", o.name)
        } else {
            format!(
                "--{}={}..{}",
                o.name,
                format_option_limit(o.low),
                format_option_limit(o.high)
            )
        };
        let val_str = format_value(b, o.value);
        println!("  {:<26} {} [{}]", buffer, o.description, val_str);
    }
}

/// C: `ignore_embedded_option_for_fuzzing` — with QUIET undefined only
/// `quiet` is skipped (`embedded` is compiled out of this build).
fn ignore_embedded_option_for_fuzzing(name: &str) -> bool {
    name == "quiet"
}

/// C: `kissat_print_embedded_option_list`.
pub fn print_embedded_option_list() {
    for o in OPTION_TABLE {
        if !ignore_embedded_option_for_fuzzing(o.name) {
            println!("c --{}={}", o.name, o.value);
        }
    }
}

/// C: `ignore_range_option_for_fuzzing` — `log`/`embedded` checks are
/// compiled out of this build; `quiet` plus four search options are skipped.
fn ignore_range_option_for_fuzzing(name: &str) -> bool {
    if name == "quiet" {
        return true;
    }
    if name == "reduce" {
        return true;
    }
    if name == "reluctant" {
        return true;
    }
    if name == "rephase" {
        return true;
    }
    if name == "restart" {
        return true;
    }
    false
}

/// C: `kissat_print_option_range_list` — `name low default high` lines.
pub fn print_option_range_list() {
    for o in OPTION_TABLE {
        if !ignore_range_option_for_fuzzing(o.name) {
            println!("{} {} {} {}", o.name, o.low, o.value, o.high);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_has_all_158_options_plus_the_structure_pass() {
        // kissat's 158 plus the nine struct* options (plan section 11,
        // 2026-10-07), walkshare, walkstall (2026-10-13), gauss, gausseffort,
        // gausslimit, gaussyield, gausswindow (2026-10-15/17),
        // structarith, structarithticks (2026-10-19), structsort,
        // structsortticks (2026-10-26), structdiv, structdivticks
        // (2026-10-27), structdd, structddticks (2026-10-31), the ten
        // card* options (2026-11-01), structpoints, structpointsticks
        // (2026-11-05), freeread, freereadticks (2026-11-09) and the nine
        // control options ctlfirst, ctlsplit, ctlsplitbits, ctlsplitcase,
        // ctlsplitlevels, ctlsplitticks, ctlreadticks, ctlsplitratio,
        // ctlsplitclauses (2026-11-14), and assumeconflicts, assumeticks,
        // inccnf, ctlsplitassume, ctlsplitassumeload (2026-11-15, branch
        // assumptions), structdivassume (2026-11-18), structnum,
        // structnumticks (2026-11-19), rolecount (2026-11-22), the
        // thirteen guide* options (2026-11-23, an experiment), roleread
        // (2026-11-24), memlimit, memwhole (2026-11-25), structarithunfuse,
        // structkara (2026-12-01, bead skz.28), and structweigh,
        // structweighclauses, structweighticks (2026-12-01, bead d96.7),
        // and structpair, structpairticks (2026-12-02, bead d96.17), and
        // carddemand, carddemandticks (2026-12-06, bead d96.19), and
        // structmatch, structmatchticks (2026-12-06, bead d96.24), and
        // cuts, cutseffort, cutskeep, cutssize, cutssteps (2026-12-09,
        // bead d96.31.1), and structplanes, structplanesconflicts,
        // structplanesticks (2026-12-09, bead d96.31.3), and structenum,
        // structenumbits, structenumdelay, structenumreadticks,
        // structenumticks (2026-12-09, bead d96.31.6), and structenumwide
        // (2026-12-12, bead d96.31.8), and gausssubsumed (2026-12-12, bead
        // d96.31.9), and structsymlex, structsymlexvars (2026-12-13, bead
        // d96.31.10)
        // modeselect (2026-12-14, bead d96.32.1)
        // structparts, structpartsreadticks, structpartsticks (2026-12-19,
        // bead dhs.1)
        // structexcl, structexclticks (2026-12-21, bead d96.47)
        // factortwin, factortwinmin, factortwinrounds, factortwinshare,
        // factortwinsize, factortwinticks (2026-12-21, bead d96.49)
        // structpartscut, structpartscutticks (2026-12-21, bead d96.48)
        // freewalkswap, freewalkswapreadticks, freewalkswaptenure,
        // freewalkswapticks (2026-12-21, bead d96.87)
        // carddemandcover, carddemandcoverticks (2026-12-21, bead d96.51)
        // structpartsequiv, structpartsequivticks (2026-12-23, bead d96.94)
        // structtensor, structtensorclauses, structtensorticks (2026-12-23,
        // bead d96.53)
        // freewalkrel, freewalkrelreadticks (2026-12-23, bead d96.102)
        // structrelax, structrelaxticks, structrelaxtight (2026-12-23, beads
        // d96.76, d96.77)
        // freewalkrelticks (2026-12-24, bead d96.121)
        // structdouble, structdoubleclauses, structdoubleticks (2026-12-25,
        // bead d96.123.1)
        // structdoublemiss (2026-12-26, bead d96.123.7)
        // structmatchtight, structmatchtightrounds, structmatchtightticks
        // (2026-12-26, bead d96.52)
        // structmatchlift, structmatchliftticks (2026-12-28, bead d96.134)
        // structcancel, structcancelticks (2026-12-28, bead d96.134)
        // structexclclique, structexclcliqueticks (2026-12-30, bead
        // d96.134.4)
        // veripb (2026-12-30, bead m6x)
        assert_eq!(OPTION_TABLE.len(), 158 + 166);
    }

    #[test]
    fn the_relaxed_rows_pass_and_the_walk_over_relations_are_on_by_default() {
        // 2026-12-24, the owner's calls (bead SAT-playground-d96.122, "D2 -
        // ON" and "D5 - ON with a budget of its own of about 5 mins"); what
        // the relaxed-rows pass hands the search when the budget equals the
        // bound stays off, and so does the weighing-puzzle pass
        let options = Options::default();
        assert_eq!((options.structrelax, options.structrelaxticks, options.structrelaxtight), (1, 50_000, 0));
        assert_eq!((options.freewalkrel, options.freewalk), (1, 1));
        assert_eq!(options.structweigh, 0);
    }

    #[test]
    fn the_walk_over_relations_has_a_budget_of_its_own() {
        // 2026-12-24 (bead SAT-playground-d96.121), the owner's decision of
        // that day: "ON with a budget of its own of about 5 mins". 7.2G
        // ticks, the budget of a free-choice walk that read no table
        let options = Options::default();
        assert_eq!((options.freewalkrelticks, options.freewalkrelreadticks, options.freewalkticks), (7_200_000, 100_000, 7_200_000));
    }

    #[test]
    fn the_tensor_pass_is_on_by_default() {
        // 2026-12-24, the owner's call (bead SAT-playground-d96.122, "D3 -
        // ON (a)"): as built, with the limits that were measured
        let options = Options::default();
        assert_eq!((options.structtensor, options.structtensorclauses, options.structtensorticks), (1, 50_000_000, 5_000_000));
    }

    #[test]
    fn the_double_counting_pass_is_on_by_default() {
        // 2026-12-26, the owner's call (bead SAT-playground-d96.123.10, "1.
        // On by default"): as built and measured, with the limits of the
        // full run on the three tracks; the weighing-puzzle pass, whose
        // models this pass reaches by a reading of the clauses alone, stays
        // off
        let options = Options::default();
        assert_eq!((options.structdouble, options.structdoubleclauses, options.structdoubleticks, options.structdoublemiss), (1, 50_000_000, 300_000, 0));
        assert_eq!(options.structweigh, 0);
    }

    #[test]
    fn the_swap_moves_of_the_walk_are_on_by_default() {
        // 2026-12-23, the owner's calls of 2026-12-22 (bead
        // SAT-playground-d96.105): on, and a walk that read a table has a
        // budget of 30 minutes (46G ticks), any other walk the 7.2G it had
        let options = Options::default();
        assert_eq!((options.freewalkswap, options.freewalkswapticks, options.freewalkticks), (1, 46_000_000, 7_200_000));
    }

    #[test]
    fn the_twin_block_step_is_on_by_default() {
        // 2026-12-23, the owner's call of 2026-12-22 (bead
        // SAT-playground-d96.105), with the settings that were measured
        let options = Options::default();
        assert_eq!((options.factortwin, options.factortwinmin, options.factortwinrounds), (1, 16, 16));
        assert_eq!((options.factortwinshare, options.factortwinsize, options.factortwinticks), (100, 3, 1_000_000));
    }

    #[test]
    fn table_sorted_and_ranges_valid() {
        // C: check_table_sorted + check_ranges.
        let mut prev: Option<&str> = None;
        for o in OPTION_TABLE {
            if let Some(p) = prev {
                assert!(p < o.name, "option '{}' before option '{}'", p, o.name);
            }
            prev = Some(o.name);
            assert!(o.low <= o.high, "{}", o.name);
            assert!(o.low <= o.value && o.value <= o.high, "{}", o.name);
            assert!(o.name.len() + 1 <= OPTIONS_MAX_NAME_BUFFER_SIZE);
        }
    }

    #[test]
    fn defaults_match_table() {
        let options = Options::default();
        for o in OPTION_TABLE {
            assert_eq!(options_get(&options, o.name), o.value, "{}", o.name);
        }
        // Spot-check the config.h-macro-derived defaults.
        assert_eq!(options.target, 1);
        assert_eq!(options.stable, 1);
        assert_eq!(options.restartint, 1);
        assert_eq!(options.reluctantint, 1024);
        assert_eq!(options.reluctantlim, 1_048_576);
        assert_eq!(options.defragsize, 262_144);
    }

    #[test]
    fn the_defaults_turned_on_after_the_confirming_run() {
        // 2026-12-04, the owner's call (bead SAT-playground-ayv.2): the two
        // steps behind the arithmetic pass are on. Variable addition, set to
        // two-literal clauses only that day, is at kissat's clause size again
        // since 2026-12-06 and runs one round only (bead ayv.3):
        // factoreffort is the kissat option whose default is not kissat's
        // (50), so every stock option list gives --factoreffort=50
        let options = Options::default();
        assert_eq!((options.structkara, options.structarithunfuse), (1, 1));
        assert_eq!((options.factorsize, options.factoreffort), (5, 0));
    }

    #[test]
    fn the_pairing_pass_is_on_by_default() {
        // 2026-12-05, the owner's call after the run on both tracks (bead
        // SAT-playground-d96.17.1); its work limit is the one that was
        // measured. Every stock option list gives --structpair=0: with all
        // the other passes off the stage would run for this pass alone
        let options = Options::default();
        assert_eq!((options.structpair, options.structpairticks), (1, 100_000));
    }

    #[test]
    fn the_matching_pass_is_on_by_default() {
        // 2026-12-07, the owner's call (bead SAT-playground-d96.27); the work
        // limit is the one that was measured. Every stock option list gives
        // --structmatch=0: with the other passes off the stage would run for
        // this pass alone
        let options = Options::default();
        assert_eq!((options.structmatch, options.structmatchticks), (1, 20_000));
        // the tight sets of the matching (2026-12-26, bead d96.52): the rounds
        // with no free column since 2026-12-27, the owner's call (bead
        // d96.52.1); the rounds and the limit are the ones that were measured.
        // Every stock option list gives --structmatchtight=0
        assert_eq!((options.structmatchtight, options.structmatchtightrounds, options.structmatchtightticks), (1, 4, 20_000));
        // their column clauses and units (2026-12-28, bead d96.134): the
        // units alone since 2026-12-28, the owner's call (bead d96.134.2),
        // with the limit that was measured. Every stock option list gives
        // --structmatchlift=0
        assert_eq!((options.structmatchlift, options.structmatchliftticks), (2, 60_000));
    }

    #[test]
    fn the_cancellation_pass_is_on_by_default() {
        // 2026-12-28, the owner's call (bead SAT-playground-d96.134.2); the
        // limit is the one that was measured. Every stock option list gives
        // --structcancel=0: with the other passes off the stage would run
        // for this pass alone
        let options = Options::default();
        assert_eq!((options.structcancel, options.structcancelticks), (1, 20_000));
    }

    #[test]
    fn the_cutting_planes_pass_and_the_input_enumeration_are_on_by_default() {
        // 2026-12-11, the owner's call (bead SAT-playground-d96.31.15); the
        // limits are the ones that were measured in the run of the three
        // tracks. Every stock option list gives --structplanes=0 and
        // --structenum=0: with the other passes off the stage would run
        // for these two alone. The cardinality engine in the main search
        // (cuts) stays an experiment and is off
        let options = Options::default();
        assert_eq!((options.structplanes, options.structplanesconflicts, options.structplanesticks), (1, 20_000, 30_000));
        assert_eq!(
            (options.structenum, options.structenumbits, options.structenumdelay, options.structenumreadticks, options.structenumticks),
            (1, 34, 100, 20_000, 8_000_000)
        );
        assert_eq!(options.cuts, 0);
    }

    #[test]
    fn the_implied_pairs_are_on_by_default() {
        // 2026-12-23, the owner's call of 2026-12-22 (bead
        // SAT-playground-d96.105), with the limit that was measured
        let options = Options::default();
        assert_eq!((options.structexcl, options.structexclticks), (1, 20_000));
        // their third cover, the largest cliques first (2026-12-30, bead
        // d96.134.4): on since 2026-12-30, the owner's call (bead
        // d96.134.6), with the limit that was measured. Every stock option
        // list gives --structexclclique=0
        assert_eq!((options.structexclclique, options.structexclcliqueticks), (1, 100_000));
    }

    #[test]
    fn the_parts_pass_is_on_by_default() {
        // 2026-12-20, the owner's call (bead SAT-playground-dhs.5), with the
        // limits that were measured
        let options = Options::default();
        assert_eq!((options.structparts, options.structpartsreadticks, options.structpartsticks), (1, 400_000, 1_000_000));
    }

    #[test]
    fn the_equal_input_exchange_is_on_by_default() {
        // 2026-12-24, the owner's call (bead SAT-playground-d96.122, "D4 -
        // ON by default both": this option, and the split bound's limit
        // doubled, the next test)
        let options = Options::default();
        assert_eq!((options.structpartsequiv, options.structpartsequivticks), (1, 400_000));
    }

    #[test]
    fn the_split_bound_is_on_by_default() {
        // 2026-12-23, the owner's call of 2026-12-22 (bead
        // SAT-playground-d96.105); the limit is 60G since 2026-12-24 (30G
        // until then), the owner's call with structpartsequiv (bead
        // SAT-playground-d96.122)
        let options = Options::default();
        assert_eq!((options.structpartscut, options.structpartscutticks), (1, 60_000_000));
    }

    #[test]
    fn wide_gates_and_subsumed_parity_clauses_are_on_by_default() {
        let options = Options::default();
        assert_eq!((options.structenumwide, options.gausssubsumed), (1, 1));
        assert_eq!(options.structsymlex, 0);
    }

    #[test]
    fn the_demand_checks_cover_choice_is_on_by_default() {
        // 2026-12-23, the owner's call of 2026-12-22 (bead
        // SAT-playground-d96.105): both parts, with the limit that was
        // measured
        let options = Options::default();
        assert_eq!((options.carddemandcover, options.carddemandcoverticks), (3, 20_000));
    }

    #[test]
    fn counts_as_rows_are_on_by_default() {
        // 2026-12-06, the owner's call (bead SAT-playground-d96.21); the work
        // limit of the read is the one that was measured. The option acts
        // only with the count engine on, and every stock option list gives
        // --carddemand=0 beside --card=0
        let options = Options::default();
        assert_eq!((options.card, options.carddemand, options.carddemandticks), (1, 1, 20_000));
    }

    #[test]
    fn parse_value_forms() {
        assert_eq!(parse_option_value("true"), Some(1));
        assert_eq!(parse_option_value("false"), Some(0));
        assert_eq!(parse_option_value("0"), Some(0));
        assert_eq!(parse_option_value("-17"), Some(-17));
        assert_eq!(parse_option_value("13e5"), Some(1_300_000));
        assert_eq!(parse_option_value("0e123123123"), Some(0));
        assert_eq!(parse_option_value("2^11"), Some(2048));
        assert_eq!(parse_option_value("2^30"), Some(1 << 30));
        assert_eq!(parse_option_value("3^0"), Some(1));
        assert_eq!(parse_option_value("0^123123123"), Some(0));
        assert_eq!(parse_option_value("1^23"), Some(1));
        assert_eq!(parse_option_value("2147483647"), Some(i32::MAX));
        assert_eq!(parse_option_value("-2147483648"), Some(i32::MIN));
        assert_eq!(parse_option_value("2147483648"), None);
        assert_eq!(parse_option_value("00"), None);
        assert_eq!(parse_option_value("2^00"), None);
        assert_eq!(parse_option_value("0^0"), None);
        assert_eq!(parse_option_value("13e55"), None); // two exponent digits
        assert_eq!(parse_option_value("2^100"), None); // three exponent digits
        assert_eq!(parse_option_value(""), None);
        assert_eq!(parse_option_value("-"), None);
        assert_eq!(parse_option_value("x"), None);
        assert_eq!(parse_option_value("1x"), None);
    }

    #[test]
    fn parse_arg_forms() {
        assert_eq!(options_parse_arg("--chrono"), Some(("chrono", 1)));
        assert_eq!(options_parse_arg("--no-chrono"), Some(("chrono", 0)));
        assert_eq!(options_parse_arg("--chrono=true"), Some(("chrono", 1)));
        assert_eq!(options_parse_arg("--decay=200"), Some(("decay", 200)));
        assert_eq!(options_parse_arg("--decay=201"), None); // out of range: reject
        assert_eq!(options_parse_arg("--no-decay"), None); // low is 1
        assert_eq!(options_parse_arg("--unknown"), None);
        assert_eq!(options_parse_arg("-chrono"), None);
    }

    #[test]
    fn parse_name_forms() {
        assert_eq!(parse_option_name("--chrono=1", "chrono"), Some("1"));
        assert_eq!(parse_option_name("--no-chrono", "chrono"), Some("0"));
        assert_eq!(parse_option_name("--chrono", "chrono"), None);
        assert_eq!(parse_option_name("--chronolevels=5", "chrono"), None);
    }

    #[test]
    fn set_clamps_and_returns_previous() {
        let mut options = Options::default();
        assert_eq!(options_set(&mut options, "decay", 1000), 50);
        assert_eq!(options.decay, 200); // clamped to high
        assert_eq!(options_set(&mut options, "decay", -7), 200);
        assert_eq!(options.decay, 1); // clamped to low
        assert_eq!(options_set(&mut options, "bogus", 3), 0);
    }

    #[test]
    fn format_matches_kissat() {
        assert_eq!(format_value(false, 1000), "1e3");
        assert_eq!(format_value(false, 100_000), "1e5");
        assert_eq!(format_value(false, 1024), "2^10");
        assert_eq!(format_value(false, 50_000_000), "5e7");
        assert_eq!(format_value(false, 990), "990");
        assert_eq!(format_value(false, i32::MAX), "INT_MAX");
        assert_eq!(format_value(true, 1), "true");
        assert_eq!(format_value(true, 0), "false");
    }
}
