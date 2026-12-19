# How much of a formula does a refutation use?

Abstraction with refinement hides a part of a formula, solves the rest
and puts back what turns out to be needed. It can only pay where the
answer needs a small part. The module experiments before this one
([small parts of a CNF](cnf-modules.md)) hid blocks of at most 16
variables and found no gain. They never measured whether our slow
formulas have large parts a refutation does not touch. This does.

**Result.** On 13 of 40 slow refutations the checked proof uses 1% to
21% of the input clauses, and that part solved alone takes 0.12 of the
full formula's work (geometric mean; 12 of the 13 under half). On the
other 27 the proof uses 35% to 99.5% and the part alone is not cheaper
in any way that would carry a build. (The first run gave a core for 35
formulas. A second run with a longer proof check added five, none of
them with a small core.) Which formulas are which goes by
family: the puzzle and unrolled formulas of the first group, the
hardware and algebraic formulas of the second.

**What it means for the formulas we have not solved.** Little, so far.
Of the 55 formulas of 2025 unsolved at 1,800 seconds, the first group's
families hold nine: six pyramid formulas, all with a model, which a
measurement of refutations does not speak for; two sudoku formulas of
unknown answer; and one `g2-t` formula that is refuted in 1,938
seconds. Those three are the formulas this could reach.

**Recommendation.** Do not build yet. The core is known only after the
proof. The next step is to measure whether a search points at its core
early, on the 13 formulas where we know the core, and then on the three
unsolved ones. It is a measurement with a recording build and no solver
change.

## One example

An unsatisfiable core is a subset of a formula's clauses that is
unsatisfiable by itself. Take seven clauses over `a, b, c, x, y, z`.

```
C1 (a ∨ b)    C2 (a ∨ ¬b)    C3 (¬a ∨ c)    C4 (¬a ∨ ¬c)
C5 (¬c ∨ x)   C6 (¬x ∨ y)    C7 (¬y ∨ z)
```

| Step | What the solver does | Clauses used |
|---|---|---|
| 1 | Decides `a = 0`. C1 forces `b = 1`. C2 is falsified: a conflict. | C1, C2 |
| 2 | Conflict analysis gives the learned clause `(a)`. | |
| 3 | `a = 1` holds without a decision. C3 forces `c = 1`. C4 is falsified: the formula is refuted. | C3, C4 |
| On the way | `c = 1` also forces `x`, `y` and `z` through C5, C6, C7. | none the refutation needs |

1. The proof the solver writes is its learned clauses in order: `(a)`,
   then the empty clause. The proof checker drat-trim replays it
   backwards. For the empty clause it needs `(a)`, C3 and C4. For `(a)`
   it needs C1 and C2. It never marks C5 to C7.
2. **The core** is C1 to C4, four of seven clauses, over three of six
   variables.
3. **The core alone** is refuted with two forced assignments, `b` and
   `c`. The full formula makes up to five.
4. **The input restricted to the core's variables** keeps every input
   clause whose variables are all among `a, b, c`. Here that is again C1
   to C4. In a real formula it holds more than the core: clauses over
   the same variables that this proof happened not to use.

The tool's self-test runs this formula with this proof through the real
checker and gets clauses 1 to 4.

## What was measured

1. **Sample**, fixed before any core was looked at: the 42 training
   formulas of 2025 that the default refuted by search in 120 seconds or
   more in the run of 2026-12-15 (seed 0, 1,800 seconds). Thirty took
   300 seconds or more. Formulas a pass refutes before the search, and
   the control split's, are not in it.
2. **Core 1.** Solve the formula at seed 0 with a proof. Run the proof
   gate with the core asked for (`drat-trim -c`), and map the core back
   to the formula's own clause lines. Where the solver's structure stage
   derived clauses before the search, the proof is a proof of the input
   plus those clauses; a derived clause the proof uses is kept in the
   core's file and counted apart.
3. **Cores 2 and 3.** Solve core 1 alone the same way and take its
   core, then that core's. A first core is not minimal.
4. **The restricted formula**: every input clause over variables of
   core 1 only, with core 1's derived clauses. It is what hiding whole
   variables could reach, where a core needs single clauses guessed.
5. **Comparison.** The full formula, core 1 and the restricted formula
   at seeds 0, 1 and 2, each under a work limit of 80 billion ticks. A
   tick is the solver's count of its own operations; it does not depend
   on the machine's load. Every answer goes through the proof gate. A
   ratio is the geometric mean, over the seeds where both runs answered,
   of the part's work over the full formula's at the same seed.
6. **How far three proofs agree.** The cores of the full formula at
   seeds 1 and 2 are kept too. "In all three cores" is the share of
   input clauses that all three hold.

## Results

Forty formulas have a core. In the first run 35 did; for seven the
checker did not finish the full proof in 7,200 seconds. A second run
gave those seven 40,000 seconds and five of them got a core ("The
second run" below; column `core_check_limit` is 40000 in their rows and
7200 in the other 35, which are the first run's rows unchanged). The
group table holds all 40. The per-formula table and the sections after
it are of the first run's 35.

| | Small core | Middle | Nearly all |
|---|---|---|---|
| Formulas | 13 | 13 | 14 |
| Core, share of input clauses | 0.8% to 20.8%, median 4.9% | 35.3% to 72.9%, median 61.6% | 91.6% to 99.5%, median 93.8% |
| After two more rounds | 0.3% to 13.6% | 14.7% to 67.2% | 91.4% to 99.3% |
| Work, core alone / full | 0.12 (0.05 to 0.87) | 0.83 (0.34 to 1.51) | 0.89 (0.69 to 1.36), 13 formulas |
| Core alone under half the work | 12 of 13 | 2 of 13 | 0 of 13 |
| Work, restricted formula / full | 0.17 (0.04 to 0.92) | 0.97 (0.65 to 1.54) | 1.03 (0.75 to 1.28) |
| Restricted formula under half | 12 of 13 | 0 of 13 | 0 of 14 |
| Clauses of the proof that the check uses | 0.4% to 69% | 23% to 75% | 19% to 85% |
| Families | pyramid 7, sudoku 2, `g2-t`, `spg`, `brocard`, `at-least-two` | `grs` 4, `goldcrest` 2, pyramid, colouring, `manthey`, `gensys`, `et-tc`, `shuffling`, `SAT_dat` | `oski` 8, `itc99` 2, hardware model checking steps 3, `cfi-rigid` |

The groups are cut at a core of 25% and of 80%. The cut was drawn after
the table was seen; nothing lies between 20.8% and 35.3%, or between
72.9% and 91.6%.

### Every formula

"Core" and the next four columns are shares of the input. "Proof
clauses used" is the share of the clauses the solver added to its proof
that the checked proof needs. The last three columns are geometric means
over the three seeds.

| Formula | Family | Input clauses | Core | After two more rounds | Variables in the core | Restricted formula | Proof clauses used | In all three cores | Conflicts, core / full | Work, core / full | Work, restricted / full |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `g2-T49.2.0` | g2-t | 14,480,272 | 0.8% | 0.3% | 1.6% | 1.3% | 0.4% | 0.4% | 0.03 | 0.056 | 0.042 |
| `spg_300_300` | spg | 2,603,816 | 1.9% | 1.7% | 7.4% | 5.2% | 2.4% | 1.3% | 0.12 | 0.077 | 0.087 |
| `at-least-two-traffic_kkb_unknown` | at-least-two | 1,541,429 | 3.3% | 2.4% | 1.6% | 10.8% | 40.4% | 0.0% | 0.66 | 0.316 | 0.476 |
| `sudoku-N30-28` | sudoku | 2,262,803 | 3.8% | 2.5% | 5.7% | 4.8% | 8.8% | 2.7% | 0.50 | 0.088 | 0.094 |
| `sudoku-N30-15` | sudoku | 2,262,695 | 4.3% | 2.6% | 6.7% | 5.5% | 7.8% | 2.9% | 0.62 | 0.104 | 0.129 |
| `bp4_BC012_AM_IXA_LPI` | pyramid | 874,467 | 4.8% | 2.8% | 19.3% | 16.4% | 12.5% | 4.1% | 0.11 | 0.075 | 0.085 |
| `brocard_problem_large` | brocard | 5,600,871 | 4.9% | 4.2% | 17.2% | 17.4% | 8.7% | 4.0% | 1.74 | 0.201 | 0.410 |
| `bp4_BC012_IXA_LPI_FPBLE` | pyramid | 803,356 | 8.6% | 6.0% | 31.6% | 32.0% | 12.8% | 7.5% | 0.07 | 0.047 | 0.046 |
| `bp4_CSO_AM_IXA_LP` | pyramid | 933,756 | 9.2% | 3.1% | 36.4% | 35.1% | 17.5% | 7.5% | 0.16 | 0.109 | 0.256 |
| `bp4_AM_IXA_FPBLE` | pyramid | 826,126 | 10.6% | 7.4% | 34.7% | 35.2% | 22.1% | 9.8% | 0.12 | 0.080 | 0.154 |
| `bp4_BC012_CSO_IXA_LP` | pyramid | 928,103 | 10.6% | 3.2% | 40.0% | 38.9% | 24.8% | 7.8% | 0.23 | 0.139 | 0.261 |
| `bp4_CSO_LP_FPBLE_ZR_YS` | pyramid | 448,719 | 16.1% | 13.6% | 86.2% | 84.8% | 69.1% | 15.1% | 0.98 | 0.866 | 0.916 |
| `bp4_CB_LP_FPBLE` | pyramid | 667,246 | 20.8% | 11.3% | 67.6% | 62.9% | 32.5% | 17.6% | 0.31 | 0.182 | 0.433 |
| `bp4_CB_CSO_LP_FPBEQ_FPBLE` | pyramid | 664,556 | 35.3% | 14.7% | 91.8% | 92.7% | 56.4% | 32.1% | 0.38 | 0.339 | 0.751 |
| `myciel6-cn.used-as.sat04-319` | colouring | 9,915 | 51.4% | 51.4% | 99.9% | 99.9% | 59.8% | 51.4% | 1.02 | 0.983 | 0.999 |
| `manthey_single-ordered-initialized` | manthey | 73,350 | 52.7% | 45.8% | 75.3% | 85.3% | 65.5% | 45.9% | 1.01 | 0.499 | 0.944 |
| `goldcrest-and-11` | goldcrest | 1,508,766 | 61.1% | 44.7% | 94.6% | 90.7% | 36.6% | — | 0.79 | 0.574 | 0.822 |
| `grs-32-128` | grs | 739,198 | 61.3% | 60.1% | 99.9% | 99.8% | 48.0% | 60.4% | 0.92 | 0.996 | 0.934 |
| `QG7-gensys-icl006.sat05-3132` | gensys | 17,199 | 61.6% | 60.7% | 60.7% | 87.6% | 74.7% | 60.4% | 1.08 | 1.027 | 1.538 |
| `grs-32-64` | grs | 262,100 | 64.1% | 63.0% | 99.7% | 99.6% | 54.7% | 63.1% | 1.13 | 1.112 | 1.068 |
| `grs-160-48` | grs | 490,532 | 66.9% | 66.0% | 96.7% | 96.7% | 59.1% | 65.7% | 1.31 | 1.132 | 1.128 |
| `1-ET-256-K-65` | et-tc | 456,502 | 67.2% | 56.5% | 86.2% | 96.8% | 39.4% | 50.6% | 1.53 | 1.508 | 1.077 |
| `shuffling-1-s1769330284` | shuffling | 26,019 | 72.9% | 67.2% | 93.7% | 93.3% | 33.1% | 69.4% | 0.94 | 0.853 | 0.911 |
| `2018D_VexRiscv-regch0-20-p1_step` | hwmc step | 1,710,014 | 91.6% | 91.5% | 90.6% | 91.6% | 84.8% | — | 1.04 | 0.800 | 0.890 |
| `oski15a01b20s_opt` | oski | 1,550,302 | 93.4% | 91.5% | 98.7% | 98.5% | 33.1% | 92.4% | 1.09 | 1.124 | 0.752 |
| `oski15a01b09s_opt` | oski | 1,554,450 | 93.5% | 91.7% | 98.6% | 98.5% | 31.9% | 92.7% | 0.83 | 0.826 | 1.001 |
| `oski15a01b01s_opt` | oski | 1,556,955 | 93.5% | 91.6% | 98.5% | 98.3% | 25.5% | 92.6% | 0.68 | 0.721 | 1.121 |
| `oski15a01b40s_opt` | oski | 1,553,818 | 93.7% | 91.6% | 98.6% | 98.4% | 37.7% | 92.7% | 0.62 | 0.713 | 1.191 |
| `oski15a01b45s_opt` | oski | 1,552,964 | 93.8% | 91.6% | 98.8% | 98.7% | 27.1% | 93.0% | 0.82 | 0.866 | 1.096 |
| `oski15a01b39s_opt` | oski | 1,551,752 | 93.8% | 91.4% | 98.8% | 98.5% | 32.4% | 92.7% | 0.84 | 0.858 | 1.284 |
| `oski15a01b41s_opt` | oski | 1,550,959 | 93.8% | 91.6% | 98.8% | 98.6% | 18.8% | 92.8% | 0.63 | 0.688 | 0.863 |
| `oski15a01b42s_opt` | oski | 1,549,790 | 93.9% | 91.6% | 98.8% | 98.7% | 33.4% | 92.8% | 0.85 | 0.860 | 0.970 |
| `nla-digbench-scaling_dijkstra-u` | hwmc step | 19,317,399 | 98.5% | — | 98.5% | 98.5% | 28.0% | 98.5% | — | — | 1.021 |
| `b18` | itc99 | 473,169 | 99.4% | 99.2% | 99.9% | 99.9% | 30.1% | 99.3% | 1.00 | 0.987 | 1.212 |
| `b19_1` | itc99 | 927,579 | 99.5% | 99.3% | 99.9% | 99.9% | 32.6% | 99.3% | 1.01 | 1.045 | 1.052 |

A dash under "In all three cores" means the checker did not finish the
full formula's proof at seed 1 or 2 in 3,600 seconds.

## What the small-core group shows

Read against the example: there the core was four of seven clauses and
the three others cost three forced assignments. In `g2-T49` the core is
111,000 of 14.5 million clauses, over 67,000 of 4.2 million variables.

1. **Two different savings.** On `g2-T49`, `spg` and six pyramid
   formulas the core alone needs far fewer conflicts: 0.03 to 0.31 of
   the full formula's. The search itself is shorter when the rest is not
   there. On the two sudoku formulas the conflicts only halve, and each
   conflict costs a sixth of the work (16,100 ticks a conflict in the
   full formula, 2,800 in the core). On `brocard` the core needs 1.7
   times the conflicts and still a fifth of the work: its 6,000
   conflicts are a small part of what the solver does to 5.6 million
   clauses.
2. **Hiding whole variables gets most of it.** The restricted formula
   keeps every input clause among the core's variables. It takes 0.17
   of the work against the core's 0.12, and is under half on the same 12
   formulas. So the gain does not depend on guessing single clauses.
3. **Three seeds find nearly the same core.** On 12 of the 13 formulas
   between 50% and 94% of core 1 is in the cores of all three seeds. The
   needed part is a property of the formula more than of one run. The
   exception is `at-least-two`: its three cores share no clause. That
   formula holds two copies of one problem, and each proof refutes it
   its own way.
4. **Most of what the search learned was not needed.** On `g2-T49` the
   checked proof uses 0.4% of the clauses the solver added to its proof;
   on `spg` 2.4%; on the sudoku formulas 8% to 9%; on six pyramid
   formulas 12.5% to 32.5%.
5. **One pyramid formula is in the group by its core and not by its
   work**: `bp4_CSO_LP_FPBLE_ZR_YS`, core 16%, work 0.87. Its core holds
   86% of the variables.

## A core is what a proof needs, not what a search needs

1. `nla-digbench` is refuted in 7.8 billion ticks with 65,000
   conflicts. Its core is 98.5% of its 19.3 million clauses. **The core
   alone was not refuted within 80 billion ticks at any of three
   seeds.** The restricted formula, also 98.5% of the input, is refuted
   in 1.02 of the full formula's work. The 287,000 clauses the proof
   does not use are ones the solver's simplification does use: without
   them variable elimination removes 37% of the variables where it
   removed 26%, and the search that follows does not finish.
2. `1-ET-256-K-65`, core 67%, takes 1.5 times the work alone.
3. In the "nearly all" group the core alone is at 0.85 (the first run's
   11 formulas; 0.89 over 13 with the second run's two) and the
   restricted formula at 1.03. The eight `oski` formulas make most of
   the first number (0.69 to 1.12 each). The full `oski` formula's own
   work differs by 1.3 to 2.9 times between its three seeds, so those
   ratios are not a difference.

So a design that hides part of a formula should hide variables with all
their clauses, and should expect nothing where the proof touches most
variables.

## The formulas still unsolved

The owner's question for this line is what it does for the formulas we
have not solved. On 2026-12-15 the default left 55 formulas of 2025
unsolved at 1,800 seconds. The sample's families hold 13 of them.

| Family | Unsolved | What is known of them | What the family's sample formulas show |
|---|---:|---|---|
| pyramid | 6 | All six have a model; five are found within 5,000 s | Seven of eight refuted siblings have a small core. A refutation's core says nothing about finding a model. |
| sudoku | 2 | Answer unknown; no answer in 5,500 s | Both refuted siblings: core 4%, 0.09 and 0.10 of the work |
| `g2-t` | 1 | Refuted in 1,938 s | `g2-T49`: core 0.8%, 0.06 of the work |
| `et-tc` | 2 | Answer unknown | Core 67%, 1.5 times the work alone |
| colouring | 1 | Has a model | Core 51%, the same work |
| `ncc` | 1 | Refuted in 2,431 s | No core: the checker did not finish in 40,000 s |

The other 42 unsolved formulas of 2025 are in families with no slow
refutation in the sample: oddball 8, argumentation 7, lockchart 7,
timetable 4 and 16 more. Given 5,000 seconds on 2026-12-13, 25 of the
year's unsolved formulas were answered: 21 with a model, 4 refuted. A
measurement of refutations does not reach most of them.

So for the hypothesis "some unsolved formulas need better search, not a
stronger theory", this gives three formulas of 2025 where it could
hold: two sudoku and one `g2-t`. It does not show that it holds: their
cores are not known, and a solver does not know a core before it has a
proof. The tracks of 2023 and 2024 were not looked at.

## The second run

Did the seven formulas without a core hide a small one? **No: five got
a core with 40,000 seconds for the check, and none is small.**

In the example, drat-trim marks C1 to C4 as it replays the proof
backwards. On these seven formulas that replay did not end in 7,200
seconds, so no clause was marked. The second run repeats the same
steps for them with 40,000 seconds for a check that a core is taken
from (3,600 seconds for a comparison run, as before).

| Formula | Family | Input clauses | Core | After two more rounds | Core alone / full | Restricted / full | Group |
|---|---|---:|---:|---:|---:|---:|---|
| `SAT_dat.k100-24_1_rule_2` | `sat-dat` | 6,356,692 | 43.7% | 17.1% | 0.69 | 0.65 | middle |
| `goldcrest-and-14` | `goldcrest` | 2,148,797 | 65.1% | 48.1% | 0.70 | 0.83 | middle |
| `grs-256-64` | `grs` | 958,750 | 67.1% | 66.4% | 1.16 | 1.25 | middle |
| `x-epic_a19-p16_step` | hardware model checking step | 4,317,588 | 93.1% | 92.9% | 1.36 | 1.07 | nearly all |
| `cfi-rigid-s2-0064-04-or_2` | `cfi-rigid` | 15,027,328 | 98.5% | not finished | 0.95 | 1.00 | nearly all |
| `bivium-39-200` | `crypto-cipher` | 5,505 | no core | | | | |
| `ncc_none_21015_5_3_3_0_0_11` | `ncc` | 5,959,122 | no core | | | | |

1. `SAT_dat` and `goldcrest-and-14` show a modest gain that holds at
   every seed. On `SAT_dat` the core alone takes 0.67 to 0.71 of the
   full formula's work at the three seeds and the restricted formula
   0.64 to 0.66, while the three full runs are within 1.07 of each
   other. On `goldcrest-and-14` the core alone takes 0.66 to 0.73. A
   third of the work is far from the tenth of the small-core group.
2. `ncc` is the one family here with an unsolved formula of 2025
   (refuted in 2,431 s). It has no core, so the measurement stays silent
   on it.
3. The other 35 rows of the table file are the first run's, field for
   field.
4. The restricted formula of `cfi-rigid` is the formula itself (every
   variable is in the core), so its ratio of 1.00 is the same run made
   twice.
5. Most checks of the comparison runs on these five did not finish in
   their 3,600 seconds: 33 of their 50 runs. The ratios above are over
   all answers. Over answers with a passed check each core ratio has
   one seed left and differs for `x-epic` (1.70), `cfi-rigid` (0.84)
   and `grs-256-64` (1.05); the columns ending in `_checked` have them.
   The 40,000 seconds went to the chain of checks at seed 0 only, so
   none of the five has a core at seeds 1 and 2 and the column
   `cores_common` is empty for them.

## Caveats

1. **A core is known only after a proof.** The ratios are what a search
   would gain if it were handed the needed part. No method here finds
   that part.
2. **Refutations only.** A formula with a model has no core.
3. **A sample of formulas we solve**: training formulas of one year,
   refuted in 120 to 1,500 seconds. What it says about a family's
   unsolved members is by likeness.
4. **Cores are not minimal.** Two more rounds shrink them, in the
   small-core group from a median of 4.9% to 3.1%.
5. **The solver reads a core file as a new formula.** Its structure
   stage derives other clauses there (on two pyramid formulas 18,900
   unit clauses from the input, 2 and 6 from the core; the derived
   clauses the proof uses are carried in the core's file). The comparison is of the
   whole solver on each file.
6. **Three seeds.** A ratio near 1 is not resolved: a full formula's
   work differs between its three seeds by up to 1.6 times in the
   small-core group and up to 2.9 times on `oski`. The small-core
   ratios, 0.05 to 0.3, are well outside that.
7. **Two formulas have no core.** The checker did not finish the full
   proof of `bivium` or of `ncc` in 40,000 seconds either.

## Checks

The run table holds 401 solver runs (the first run's held 356). The
second run added 45 and made the seven formulas' full runs at seed 0
again for their proofs; those seven rows replace the first run's, with
the same work. 398 of the 401 answered UNSATISFIABLE: the proof gate
confirmed 354 of those answers and did not finish 44 within its time
limit (first run: 353, 337 and 16). Three runs reached the work limit.
The column `differs_from_first_run` is about one run made twice inside
the tool, not about the two measurement runs; it is empty in every row.

No run answered SATISFIABLE, no proof was rejected, and no run stopped
without an answer before its limit. The three runs at the work limit are
`nla-digbench`'s core alone. The unfinished checks are the full proofs
of `bivium` and `ncc`, one core of `cfi-rigid`, and comparison runs
(3,600 seconds each) on `goldcrest-and-11`, `goldcrest-and-14`,
`VexRiscv`, `x-epic`, `grs-160-48`, `grs-256-64`, `SAT_dat` and
`cfi-rigid`. Ratios over checked
answers only are in the table file; in the small-core group they equal
the ratios over all answers, since every check there passed.

The frozen build repeats the search of 2026-12-15 on all 42 formulas:
the full formula at seed 0 has the same conflict count as in that run.

## Decision

Bead `SAT-playground-d96.38`, abstraction with refinement on modules,
waited on this.

1. **Measure whether a search points at its core early** (recommended).
   Record, in a private build, which input clauses the conflicts of a
   run use. On the 13 small-core formulas: after 1%, 5% and 20% of the
   run, how much of the core is in the used set, and how large is the
   set? Then, with no solver change, on the two unsolved sudoku formulas
   and the unsolved `g2-t` formula: solve the used set alone; put back
   the clauses a model violates; repeat. A refutation of a subset is a
   refutation of the formula, so every answer has a proof.
2. **Build it now** as an option that is off: a phase at a restart that
   solves the formula restricted to the variables of recent conflicts.
   Not before step 1: nothing yet shows the needed part can be found.
3. **Close the line.** The effect is real on 13 formulas we already
   solve; on 2025 it could reach three unsolved formulas.

## Reproduction

```bash
python3 tools/core_measure.py selftest
python3 tools/core_measure.py select        # benchmarks/rl/core_sample_2026-12-17.tsv
python3 tools/core_measure.py run --jobs 32 --cores 0-15,18-33
# the second run: the seven formulas without a core, 40,000 s for the check
python3 tools/core_measure.py run --resume --jobs 7 --cores 0-6 --check-wall 40000 \
  --only 0ed8c0643867 99718c1729a8 9d7caee59e9d b27017cae233 c0bd86bd7ca2 fcc4c4522c54 fe851239cedd
python3 tools/core_measure.py report        # the two tables below
```

Tables: [the sample](../benchmarks/rl/core_sample_2026-12-17.tsv),
[one row a formula](../benchmarks/rl/core_measure_2026-12-17.tsv),
[one row a run](../benchmarks/rl/core_runs_2026-12-17.tsv). In the
first, `core1_input` and `core1_derived` count the core's input and
derived clauses, `restricted_input` the restricted formula's,
`cores_common` and `cores_union` the input clauses in all three and in
any of the three seeds' cores, and a column ending in `_checked` uses
only the seeds where both answers passed their check. In the second,
`check` is the gate's verdict and `stage_clauses` the number of clauses
the structure stage derived.

The solver is the release build of commit `2ec299b` (sha256
`e9f6ed87…`), frozen as `log/core-2026-12-17/sat-solver`. Intel Xeon
Gold 6154, 32 processes each on its own core, 16,000 MiB a solver run,
32,000 MiB a checker. The first run took from 10:05 to 19:06 on
2026-12-17; the second, seven processes on cores 0 to 6, from 19:07 that
day to 04:57 on 2026-12-19.
Local records are in `log/core-2026-12-17/`. The 2026 holdout was not
read. No solver source or default changed.

The tool went through ten rounds of Codex review before the run's
records were read: the first found that comparison runs' proofs were
removed unchecked, and the run was started again with every answer
checked. The write-up of the second run was not reviewed by Codex: the
reviewer declined three times, naming its policy on cipher-derived
benchmarks (`bivium` is one of the 42 formulas). A fresh agent checked
every number against the two tables instead and its findings are in.
Bead `SAT-playground-d96.45`.
