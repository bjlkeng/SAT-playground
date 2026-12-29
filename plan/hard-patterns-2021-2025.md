# What makes the 2021–2025 SAT formulas hard?

Research report, 27 December 2026. The question is why the default solver missed so many formulas in 2021, and where stronger reasoning or a change to search could help across all five years.

**Measured.** Two short arguments from the input clauses give contradictions on **ten timeouts**. Five use cardinality constraints, bounds on how many literals may be true. Five use graph colouring. No entrant answered any of the ten in the published tables. The scripts checked the premises against the input. The repository's proof checkers have yet to check a derivation. The ten remain timeouts.

**Update, 2026-12-27.** The first five are now checked. Refutations written by a script from the input clauses, with only cutting-planes steps, pass VeriPB and the repository's proof gate. The checks take 0.005 s on `php12e12` and `php14e14` and 1.8 to 2.9 s on the three `rphp` formulas. 21 controls with a damaged premise are rejected. The solver does not yet make either argument (beads `d96.125`, `d96.126`, the decision `d96.134`; `log/item3-2026-12-27/REPORT.md`, not in the repository). The five Mycielski formulas were checked on 2026-12-29 (item 3 below).

**Measured.** A different set of **18 timeouts** had a competition answer within two minutes and at least seven answers within 1,800 seconds in the same year. The benchmark database labels 17 satisfiable. For 2021 alone, another entrant answered 42 of the 105 timeouts studied within 1,800 seconds. For 2022 it was 16 of 76. This accounts for 26 of the difference of 29 timeouts in the two samples. [Counting arguments](../log/patterns-2026-12-26/conditional.tsv), [colour bounds](../log/patterns-2026-12-26/colour.tsv), [competition results](../log/patterns-2026-12-26/by_year.tsv), [individual times](../log/patterns-2026-12-26/fast.tsv).

**Recommendation.** First check whether the two counting arguments can produce short proofs that the existing checkers accept. In parallel, measure how often fresh seeds find the 17 models. Most timeouts have neither of these two kinds of evidence. No change to the default follows from this study.

[Set and results](#what-was-counted) · [Patterns](#patterns-by-year-and-class) · [Fast public answers](#blind-spots-in-the-public-results) · [Ranking](#ranked-shortlist) · [Proposed beads](#proposed-beads) · [Reproduction](#reproduction-and-limits)

## A small example

**Deduction from clauses.** A row in this example is a positive clause. Write a variable as 1 when true and 0 when false. Take the seven clauses in the first three rows of the table.

| Step | Clauses or operation | Consequence |
|---|---|---|
| 1 | `(s ∨ t)` | `s + t ≥ 1` |
| 2 | `(¬s ∨ ¬b) (¬s ∨ a) (¬b ∨ a)` | At most one of `s,b` is true. Either one forces `a`. Thus `s + b ≤ a`. |
| 3 | `(¬t ∨ ¬a) (¬t ∨ b) (¬a ∨ b)` | Likewise `t + a ≤ b`. |
| 4 | Add the last two inequalities and cancel `a,b` | `s + t ≤ 0`, contradicting step 1. |

No literal propagates initially. The useful constraint here is an entire set of mutually exclusive inputs with a common consequence. With a disjunction in place of `a` the argument still works. The sum on the right can exceed one.

**Measured.** Two timeouts have exactly this cancellation with 12 and 14 sets. For the other three, first prove that each of 90, 95 or 105 conditions must hold. The resulting rows need one more true literal than their columns allow. The default made 23.3 to 47.8 million conflicts on the five. [Clause checks](../log/patterns-2026-12-26/conditional.tsv), [original runs](../log/patterns-2026-12-26/runs.tsv).

## What was counted

1. **Measured.** I used the saved seed 0 runs. Hard (H) means the fastest answer took at least 600 seconds. Unsolved (U) means no answer within 1,800 seconds. I assigned the best class once per formula, then counted it in every year it entered. For repeated timeouts the earliest run year supplies the diagnostic counters. For an answer I took the fastest run. The 2021–22 runs used the frozen default. The 2023–25 runs explicitly enabled the same double-counting step just before its default changed. See [combined results](../log/analysis-2026-12-26/combined.tsv) and the [solver README](../solver/13-kissat-rs/README.md), “On by default since 2026-12-26” and “The same work in every run”. [`j211`, `j210` with `--structdouble=1`]
2. **Measured.** The original 1,858 hashes split into 1,306 easy, 226 H and 326 U. I merged the eight 2022 entries run under a 2025 name into the corresponding 2025 hashes, taking the union of their years. Two hard entries point to the same twin. The 2022 totals by original hash were 253 easy, 52 H and 79 U. The table shows the merged counts. Other years keep their original counts. [Roster and assertions](../log/patterns-2026-12-26/roster.py).
3. **Measured.** Of the 550 distinct H or U formulas, I excluded **54 formulas of families this project's documents do not name**. I reviewed the supplied family and formula labels and excluded doubtful cases conservatively. In [the formula table](../log/patterns-2026-12-26/patterns.tsv) the last 54 rows have six empty fields, preserving only the count. All subsequent analysis uses the 496 identified rows.
4. **Measured.** I joined the saved solver diagnostics and per-entrant competition times, then counted clauses in 232 plain and 264 compressed inputs, 3,301,012,803 clauses in all. I tested specific implications against the input where clause frequencies suggested them. I ran no new solver search. Of the 193 hard answers, the logs record 147 successful checks and 46 checker timeouts. The latter are answers under the stated classification with verification still incomplete. [Run extraction](../log/patterns-2026-12-26/evidence.py), [clause counts](../log/patterns-2026-12-26/incidence.tsv), [aggregates](../log/patterns-2026-12-26/slices.py).

| Year | Easy | H | U | H studied | U studied | H answered by peers at 1,800 / 5,000 s | U answered by peers at 1,800 / 5,000 s |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2021 | 207 | 57 | 118 | 53 | 105 | 53 / 53 | 42 / 48 |
| 2022 | 251 | 51 | 79 | 44 | 76 | 42 / 42 | 16 / 27 |
| 2023 | 300 | 41 | 47 | 26 | 43 | 21 / 22 | 18 / 29 |
| 2024 | 293 | 42 | 46 | 39 | 44 | 34 / 38 | 14 / 23 |
| 2025 | 309 | 47 | 44 | 44 | 42 | unavailable | unavailable |
| Distinct | 1,300 | 224 | 326 | 193 | 303 | 142 / 147 | 88 / 124 |

**Measured.** The 2021 run itself solved 263 of 382, below the [prior expectation of 290–320](../log/sc2122-2026-12-26/EXPECT.md). That expectation was too high, not the field: on the same 382 formulas the best single entrant of 2021, Kissat_MAB, answered 240 within 1,800 seconds and 281 within 5,000, and the virtual best, any entrant's fastest answer, 299 and 309. For 2022 the four numbers are 235, 276, 285 and 305 on its 384 formulas, against our 302. [Competition totals](../log/sc2122-2026-12-26/competition.py). Its 119 timeouts become 118 U after using the better run of one shared formula. The 2022 run solved 302 of 381. Among the studied U, the partition by the best competition time is 42 within 1,800 seconds, 6 later and 57 with no answer for 2021. It is 16, 11 and 49 for 2022. All 13 edge-matching timeouts of 2021 are in the last group. Of ten sliding-puzzle timeouts, five had an answer inside 1,800 seconds. Track composition and the set of entrants both changed. This comparison cannot assign the gap to a solver feature. [Year totals](../log/patterns-2026-12-26/by_year.tsv), [year and family counts](../log/patterns-2026-12-26/slices.tsv).

### How many other solvers answered?

**Measured.** I counted successful entries among 46, 50, 42 and 14 competitors in 2021 through 2024. Each total below uses the largest number in any **one** public result row for the formula. Distinct totals include a 2025 entry if a previous year has results for it. I checked the original times even when the combined table left a field blank. I restored one 2024 result under its competition name, `x9-12063.sat.sanitized`, filed locally as `case6.normalised`. The nine solvers include seven within 1,800 seconds. [Competition rows, names and times](../log/patterns-2026-12-26/competition.tsv), [histogram](../log/patterns-2026-12-26/peers.tsv).

| Class and time limit | No table | 0 solvers | 1–6 | 7–19 | 20 or more |
|---|---:|---:|---:|---:|---:|
| H, 1,800 s | 39 | 12 | 21 | 38 | 83 |
| H, 5,000 s | 39 | 7 | 8 | 33 | 106 |
| U, 120 s | 38 | 243 | 20 | 2 | 0 |
| U, 1,800 s | 38 | 177 | 28 | 35 | 25 |
| U, 5,000 s | 38 | 141 | 25 | 37 | 62 |

**Measured.** Of 265 U with a table, 88 had another answer by 1,800 seconds, 36 only later and 141 none by 5,000. For 2025 a separate local comparison against six entrants overlaps 20 studied formulas. They answered one of one H and seven of 19 U. This was a selected sample. I kept it separate. [Local results](../log/patterns-2026-12-26/panel.tsv), [earlier study](blind-spots.md).

**Measured.** The 303 U have 99 satisfiable, 100 unsatisfiable and 104 unknown database labels. [Label totals](../log/patterns-2026-12-26/slices.tsv).

**Interpretation.** A database label is evidence about the expected answer. A time in another competition is a lead for a controlled comparison. Neither certifies a new answer here. Different machines, entrant variants, seeds and limits prevent speed comparisons from those times alone.

## Patterns by year and class

**Measured.** Every identified formula has one to five of the following 15 properties. Only 103 have exactly one. The thresholds are descriptive choices made for this census. No easy-formula comparison was made, so these numbers measure reach among difficult inputs. They do not measure predictive accuracy. All year and total cells give H/U. The last two columns count U answered by a peer in 1,800 seconds over U with public data, and U meeting the two-minute and seven-entrant test. The family column counts distinct supplied labels. [Predicates](../log/patterns-2026-12-26/patterns.py), [totals](../log/patterns-2026-12-26/totals.tsv), [intersections](../log/patterns-2026-12-26/slices.tsv).

| Property | 2021 | 2022 | 2023 | 2024 | 2025 | All | Families | Peer / public U | Fast U |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| conditional | 0/2 | 0/3 | 0/0 | 0/0 | 0/0 | 0/5 | 2 | 0/5 | 0 |
| colour | 4/5 | 0/0 | 0/0 | 0/0 | 0/0 | 4/5 | 1 | 0/5 | 0 |
| disjoint | 2/1 | 3/0 | 0/1 | 0/1 | 0/1 | 5/2 | 2 | 2/2 | 2 |
| domains | 6/8 | 5/6 | 5/4 | 2/10 | 2/6 | 20/33 | 12 | 10/28 | 5 |
| cardinality | 18/44 | 12/26 | 7/6 | 9/16 | 13/13 | 56/103 | 30 | 31/91 | 10 |
| negative3 | 4/18 | 0/0 | 1/1 | 7/10 | 4/6 | 16/35 | 8 | 4/29 | 0 |
| xor | 16/22 | 14/6 | 13/10 | 4/3 | 22/8 | 63/48 | 17 | 19/40 | 3 |
| guard | 10/8 | 5/22 | 3/5 | 2/8 | 4/3 | 23/44 | 20 | 14/42 | 0 |
| centre | 17/15 | 12/9 | 5/6 | 10/4 | 2/2 | 41/35 | 10 | 16/33 | 1 |
| binary | 6/10 | 14/13 | 3/11 | 14/13 | 4/18 | 40/62 | 16 | 20/46 | 8 |
| wide | 11/16 | 2/5 | 0/11 | 6/4 | 4/4 | 21/37 | 14 | 19/35 | 3 |
| limits | 25/42 | 20/34 | 17/24 | 7/12 | 30/19 | 91/129 | 39 | 38/111 | 2 |
| propagation | 16/15 | 12/21 | 7/13 | 3/7 | 9/10 | 43/64 | 30 | 17/55 | 1 |
| decisions | 13/16 | 11/26 | 6/24 | 9/10 | 20/10 | 52/83 | 28 | 30/74 | 3 |
| short | 7/16 | 4/10 | 4/12 | 12/16 | 8/12 | 34/63 | 27 | 18/53 | 6 |

### How to read the tests below

**Evidence.** Each definition is the actual test in [the classifier](../log/patterns-2026-12-26/patterns.py). The clause fields come from [the clause counter](../log/patterns-2026-12-26/clauses.cpp) and [the incidence checks](../log/patterns-2026-12-26/incidence.hpp). The solver fields come from [the runs](../log/patterns-2026-12-26/runs.tsv). A missing field cannot satisfy a positive test. Each example and time can be looked up by name in [the formula table](../log/patterns-2026-12-26/patterns.tsv) and [the entrant table](../log/patterns-2026-12-26/competition.tsv). A printed time establishes who answered. The linked publications document the relevant techniques independently. Timing does not establish that a particular technique caused the answer.

**Cost rule for every proposed test.** The numbered ideas below are hypotheses. The count in each is the measured set eligible for the test, never a projected gain. Select only those rows from the saved tables before starting the experiment. Outside that set each experiment adds zero solver work, zero extra reads and no changed options. Any controls run separately. Within the set, charge recognition, failed attempts, memory and proof checking. For a future solver change, require an existing successful recognition result or an already recorded counter before doing extra work. If identification itself needs a new scan on unrelated inputs, keep the method offline. The first hypothesis concerns stronger reasoning. The second concerns search, including preprocessing and the implementation of propagation.

| Ideas in patterns | How the first test skips unrelated inputs | What a solver implementation would still have to show |
|---|---|---|
| 1–4 | Use the saved clause witnesses, disjoint rows or domain coverage. | Reuse rows and exclusion lists already constructed. Reject the method if it needs to collect those lists on other inputs. |
| 5 | Use only runs with recovered requirements or added clauses. | Enter the test from the existing successful recovery. Bound the number of pairs considered. |
| 6–11 | Use the saved clause frequencies, relations and block savings. | Reuse information from processing short clauses, equations, gates or occurrence lists. Availability of all these predicates at zero cost is unproved. |
| 12 | Use the two saved stop statuses. | Show that the same input size or the first exhausted budget can prevent duplicated work. |
| 13–15 | Use the saved exit counters for a second run only. | Establish how early existing counters can distinguish the runs. A final ratio cannot guide an earlier decision in the same run. |

**Terms.** Preprocessing simplifies the formula before search. A clique here is a set with a negative binary clause on every pair, hence an at-most-one constraint. A matching assigns different columns to different rows. A column is an at-most-one constraint across row members. A guard is a literal whose truth activates a constraint. A pseudo-Boolean constraint is a linear inequality over Boolean variables. Cutting planes derives such inequalities by adding, scaling and dividing with rounding. A proof is a derivation that an independent checker can validate against the original clauses.

### 1. Conditional rows that give incompatible bounds · theory

**Measured.** The [detector](../log/patterns-2026-12-26/conditional.py) first selects inputs with no units or ternaries, a negative binary, both positive and mixed clauses of length at least four, and either only negative binaries or a wholly negative long clause. Six qualify. It then requires one of two complete arguments, checking the clauses and disjointness used in each. Five qualify. Removing one necessary clause of each kind rejected all 21 damaged arguments. The remaining candidate, `sgen3-n260-s62321009-sat`, gives neither contradiction. This is a narrow sufficient test. [Witness sizes](../log/patterns-2026-12-26/conditional.tsv).

1. **Cancellation.** Each member `x` of clique `G` has a clause `(¬x ∨ R)` with the same disjunction `R`. Thus `sum G ≤ sum R`. Within each side the sets are disjoint. The input side consists exactly of the output side and one required row. On `php12e12`, 144 inputs cancel against 132 output variables, leaving the 12 variables of the required row with sum at most zero. On `php14e14` it is 196 against 182.
2. **Activation.** On `rphp_p90_r90`, 90 disjoint required rows share 8,100 variables partitioned into 90 cliques. Every clique must contain a true variable. Each member implies its clique's guard. Thus all guards are true, activating 90 new rows. In every output column each pair has `(¬gᵢ ∨ ¬gⱼ ∨ ¬xᵢ ∨ ¬xⱼ)`. The two guards reduce this to a binary exclusion. The script checked 360,450 input pairs and 356,445 conditional output pairs. The new rows require at least 90 true variables and the 89 columns allow at most 89. The other two bounds are 95 against 94 and 105 against 104. [`rphp_p95_r95`, `rphp_p105_r105`]

**Default and peers.** Matching sees one row on each cancellation input. The cutting-planes helper reports 2,202 and 2,491 learned constraints and returns without an answer. Matching covers every initial row on the other three. The documented checks lack the step from saturated columns to a second guarded system. The current tight Hall work derives exclusions within rows that have exactly enough columns. None of the five has a public answer by 5,000 seconds. [A Cardinal Improvement to Pseudo-Boolean Solving](https://jakobnordstrom.se/docs/publications/CardinalImprovementPB_AAAI.pdf) recovers cardinality constraints during reasoning. The additional test here is to combine them at the input. [README](../solver/13-kissat-rs/README.md), “The matching pass”, “The double-counting pass”, “Theory engines” [`structmatch`, `structdouble`, `structplanes`, `d96.52`].

**First tests.**

1. On the two cancellation inputs, write the proof of each local inequality. For `m` inputs, sum the `m` implications and add `m−1` copies of `−sum G ≥ −1`. Divide by `m` and round the right side up to zero. Check the final cancellation first on the seven-clause example, then on both originals.
2. On the three activation inputs, derive guard units by summing row and column bounds. Test a proof that reduces the four-literal clauses to pairs before invoking the same bound again. Time the reduction and checker separately.

### 2. A recursive lower bound on the number of colours · theory

**Measured.** The [graph test](../log/patterns-2026-12-26/colour.py) starts on 17 inputs. It requires disjoint exactly-one rows covering all occurring variables, a binary exclusion across rows, no input unit, and at most ten million clauses. It takes the most frequent row width `k`. Each row is a vertex. Two vertices are adjacent if all `k` pairs of corresponding colours are excluded. A model would give a proper colouring, with different colours at adjacent vertices.

**Deduction.** Start with one edge, which needs two colours. Keep the old graph, make a copy of each vertex adjacent to all its original neighbours, and join one new vertex to every copy. Suppose the new vertex has colour red. No copy is red. The red originals are pairwise nonadjacent. Recolour each of them with its copy's colour. The old graph now uses one fewer colour. Each expansion therefore raises the lower bound by one. For an edge `u–v` the first expansion gives the five-cycle `u–v–u′–z–v′–u`. It needs at least three colours. Extra exclusions cannot invalidate this lower bound.

| Measured inputs | Vertices | Expansions | Available | Required | Pair clauses checked per input | Default |
|---|---:|---:|---:|---:|---:|---|
| Five, `Mycielski-10-hints-5` through `Mycielski-10-hints-9` | 767 | 8 | 9 | 10 | 199,764 | 5 U |
| Four, `Mycielski-11-hints-1` through `Mycielski-11-hints-4` | 1,535 | 9 | 10 | 11 | 673,550 | 4 H |

**Measured.** The recognizer found nine recursive graphs. A second function regenerated every required edge and checked the pairs. Removing one required pair broke all nine witnesses. Sorting variable numbers to label colours lost all nine after one fixed random renaming. Between rows with exactly one forbidden partner for each value on both sides, those pairs transfer the colour order. Following them along a spanning tree, a connected set of edges without cycles, restored all nine bounds. None of the eight comparison inputs gave a bound with either order. The exact recursive construction occurs in just one generator here. [Bounds](../log/patterns-2026-12-26/colour.tsv), [order recovery](../log/patterns-2026-12-26/alignment.py), [renaming test](../log/patterns-2026-12-26/alignment.tsv).

**Default and peers.** All 767 or 1,535 rows can be matched. The documented matching and symmetry checks do not derive this lower bound. No entrant answered the five U. MapleSSV answered `Mycielski-11-hints-3` in 246.444 seconds. [Hébrard and Katsirelos](https://www.ijcai.org/proceedings/2019/856) use Mycielski subgraphs for colour bounds. [Yolcu, Wu and Heule](https://www.cs.cmu.edu/~mheule/publications/SAT2020-PR.pdf) give proofs using propagation redundancy, a rule for adding clauses while preserving satisfiability. [README](../solver/13-kissat-rs/README.md), “The matching pass”, “Lexicographic ordering of interchangeable rows” [`structmatch`, `structsymlex`].

**First tests.**

1. For the nine witnesses, measure the size and checking time of a proof that removes one colour at each expansion. Begin with the five-cycle and explicitly check which proof rules the repository accepts.
2. For the 17 candidates, perturb the row order, colour order and extra exclusions independently. Count checked subgraphs recovered when recognition may ignore extra edges. Keep the eight previous rejections as controls.

### 3. Disjoint positive rows with only external exclusions · search and preprocessing

**Measured.** Every clause is positive or a negative binary. Both occur. Positive rows share no variable. No negative pair lies inside a row. Seven inputs meet all four conditions. All have a model according to the supplied labels. [Substitution test](../log/patterns-2026-12-26/substitution.cpp), [results](../log/patterns-2026-12-26/substitution.tsv).

**Deduction.** Take `(a ∨ b) (x ∨ y) (¬a ∨ ¬x)`. The model `a=b=y=1, x=0` permits both `a,b`. Turn `a` off. A true member remains in each row and the negative clause stays true. Repeating this operation and setting variables outside the rows false gives an exactly-one model whenever a model exists. Adding `(¬a ∨ ¬b)` preserves satisfiability. It is a blocked clause, meaning all resolutions on one literal give tautologies. The only clause containing `a` also contains `b`. This differs from proving that every model already satisfies the pair exclusion.

**Default and peers.** The two U are `6g_6color_366_050_04` and `vlsat2_702_14170`. MapleCaDiCaL_LBD-990_275 and kissat_crvr_gb found models in 9.57 and 17.36 seconds. The [earlier comparison](blind-spots.md) found that disabling variable elimination, which removes variables by resolution, helped the first. The default rewrites 10,772 blocks on the second. Matching and tight Hall reasoning address logically forced exclusions. [Blocked clause elimination](https://cca.informatik.uni-freiburg.de/papers/JarvisaloBiereHeule-TACAS10.pdf) explains the redundancy rule. [Neighbourhood substitution](https://www.sciencedirect.com/science/article/pii/S0004370296000185) replaces a value by another that forbids a subset of its neighbours. One round here removes zero choices on both U and three apiece on only three H, including `vlsat2_29736_3780419.dimacs`. [README](../solver/13-kissat-rs/README.md), “Twin blocks written with new variables”, “The matching pass” [`factortwin`, `structmatchtight`, `d96.52`].

**First tests.**

1. On seven, append blocked pair clauses offline. Compare the unmodified input and strengthened input with elimination both enabled and disabled. Check models against the original. The two U need 193,320 and 2,942,758 pairs respectively.
2. On the same seven, compare a linear encoding with that quadratic one. A chain of auxiliary variables records whether a preceding member is true and excludes later members once it is. First enumerate all assignments of a three-member row and verify the extension, then count clauses and propagations on the seven.

### 4. Many explicitly encoded finite domains · theory and search

**Measured.** For positive clauses of 3–512 distinct variables, check every internal pair for a negative binary. These rows require exactly one true variable. Take disjoint rows greedily in file order. The test requires coverage of at least 30% of the variables that occur. For `(a ∨ b ∨ c)` the three exclusions are needed. Omitting `(¬b ∨ ¬c)` leaves a model with both true. On `case6.normalised`, 479 exactly-one rows yield 79 disjoint rows covering 393 of 600 variables. On `rbsat-v760c43649gyes7` the 40 rows cover all 760. [Clause counts](../log/patterns-2026-12-26/incidence.tsv).

**Default and peers.** Matching records rows on 52 of 53 inputs. The solver can enforce all-different constraints, which require different rows to take different values. Pairwise exclusions can instead forbid an arbitrary selection of value pairs. [Régin's algorithm](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf) removes values unsupported by a complete matching. The specific missing test here is support for a value pair through a third row with arbitrary forbidden pairs. CaDiCaL answered the 760-variable input in 116.362 seconds. kissat-sc2024 answered `x9-12014.sat.sanitized` in 29.402. [README](../solver/13-kissat-rs/README.md), “Count and alldifferent lemmas”, “The matching pass” [`card`, `structmatch`, `d96.81`].

**First tests.**

1. On the 25 also dominated by binary clauses, intersect the permitted values of a third row under two choices. Count newly excluded pairs after removing those already proved by unit propagation under a single choice. Sample pairs before full enumeration.
2. On all 53, compare three disjoint-row selections, in file order, shortest first and most cross-row exclusions first. Count additional unsupported pairs per inspected literal with the same bound on work. Compare to the recorded matching rows. Keep row selection separate from decision order.

### 5. Recovered cardinality constraints with work left in search · theory and search

**Measured.** Require a positive number of recovered cardinality constraints, rows with a required minimum, or clauses supplied by double counting. Double counting equates the numbers of occupied sets in two partitions of the same literals into cliques. Of 159 positives, 147 have recovered constraints, 51 have minimum requirements and 41 receive clauses. These overlap. The search reports forced literals from the cardinality checks on 43. [Run fields](../log/patterns-2026-12-26/runs.tsv) [`card counts`, `card demand rows`, `structdouble handed`, `card forced`].

**Default and peers.** The solver already bounds how many required literals can fit in each row using cliques. It can also add inequalities in a helper solver. On `ktf_TF-8.tf_4_0.06_109` it reports 112 demand rows, 275 checks and no forced literal. CaDiCaL_sc2021 found a model in 20.57 seconds. On `grid-color-12-14-14-cb` it supplied 16,276 clauses and reported 9,366 forced literals. kissat-els-v3 found a model in 41.40 seconds. On `SC23_Timetable_C_488_E_50_Cl_33_D_6_T_50` it supplied 45,578 clauses and reported no forced literal. AMSAT_ took 81.52 seconds. The general methods in [cardinality detection](https://jakobnordstrom.se/docs/publications/CardinalImprovementPB_AAAI.pdf) motivate checking which inequalities actually force anything. The documented row tests do not isolate pairwise intersections under partial assignments. [README](../solver/13-kissat-rs/README.md), “Counts as rows”, “Clique covers chosen to make the bound smallest”, “The double-counting pass”, “Theory engines” [`carddemand`, `carddemandcover`, `structdouble`, `structplanes`, `d96.54`].

**First tests.**

1. On 51 with requirements, let `A` need at least `a` and `B` at least `b`. If a verified clique cover allows at most `u` true in their union, their intersection needs at least `a+b−u`. For example, two rows needing two each with at most three in total need one shared true literal. Count extra propagations on short partial assignments after the individual row tests. Start with the eight team-formation inputs, seven U.
2. On ten inputs with added clauses, explicit domains, mostly binaries and many conflicts with little propagation, compare the existing double-counting option on and off. Nine are grid-colouring formulas including all six U in this intersection. Use `58-134003` as the other generator. Compare work, checked models and fresh-seed wins before attributing a slowdown or benefit to the added clauses.

### 6. Many all-negative ternary clauses · preprocessing

**Measured.** At least a quarter of clauses have three negative literals. The [block test](../log/patterns-2026-12-26/blocks.cpp) sorts each triple and chooses one position as the singleton. Pair the other two variables. If `m` pairs have exactly the same `n` singleton neighbours, replace all `mn` clauses `(¬a ∨ ¬b ∨ ¬c)` by `m` clauses `(¬a ∨ ¬b ∨ z)` and `n` clauses `(¬z ∨ ¬c)` with a fresh `z`. Six pairs by six neighbours use 12 clauses in place of 36. Keep savings of at least 16 per block. Take the best of three separate partitions so each clause counts once.

**Default and peers.** The default groups individual literals with identical remaining short clauses. It reports zero rewritten blocks on these 51. The pair test saves 46.1–64.2% of all clauses on the nine recursive colourings, at most 1.93% on the other 42, and at most 0.62% on the 13 edge-matching U, including `b2005-p1-12x12c10h7-Ser3-0`. No entrant solved those 13. hKis-bva answered `pcmax-scheduling-m35-32274-371389-SAT.sanitized` in 105.902 seconds. Kissat_MAB_prop-no_sym took 187.696 on `Schur_160_5_d34`. [Structured reencoding](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SAT.2023.11) studies choosing useful auxiliary variables. Marginal savings say little about propagation. [Block results](../log/patterns-2026-12-26/blocks.tsv), [README](../solver/13-kissat-rs/README.md), “Twin blocks written with new variables” [`factortwin`, `d96.92`, `d96.93`].

**First tests.**

1. On the nine with at least 10% savings, price the pair rewrite as a fallback if the recursive proof is too large. Compare unit propagations under the same assignments before timing a solve. These nine add no distinct reach to the graph argument.
2. On the other 42, sample intersections of two nonidentical neighbour lists. Require disjoint proposed clause sets and recompute net savings. Stop if even a generous upper bound is small. The 13 edge-matching formulas are a negative result for exact lists.

### 7. Many complete three-variable parity equations · theory

**Measured.** An XOR equation fixes whether an odd or even number of its variables are true. On each distinct triple look for all four clauses forbidding one parity. Four times the number of such equations must reach 10% of the clause count. Of 111 qualifying formulas, **zero** retain any equations after repeatedly removing one with a variable in just that equation. The same holds if variables fixed by input units cannot be removed. For `x ⊕ y ⊕ z = 0` and `z ⊕ u ⊕ v = 1`, remove the first using `x`, then the second using `u`. Given the other variables one can recover `u` and `x` in reverse. This argument concerns only these equations. Other clauses can constrain both pivots. [Incidence measurements](../log/patterns-2026-12-26/incidence.tsv) [`xor3`, `core`, `unit_core`].

**Default and peers.** The default also recognizes equations up to eight variables and some covered by shorter clauses. Gaussian elimination adds equations modulo two to derive consequences. Seven of 111 runs report positive work in that engine. A zero does not identify the reason. kissat_gb refuted `spg_420_350` in 44.01 seconds. CadicalReorder found a model for `reconf10_145_queen6_2` in 60.45. CaDiCaL_PriPro_no_bin took 87.73 on `puzzle34_sat`. [Conflict-Driven XOR-Clause Learning](https://arxiv.org/abs/1407.6571) studies integrating parity consequences into clause learning. The missing measurement is how much remains when the other clauses restrict the eliminations. [README](../solver/13-kissat-rs/README.md), “The parity engine”, “Parity constraints with a clause subsumed by a shorter one” [`gauss`, `gausssubsumed`].

**First tests.**

1. On 111, repeat the removal allowing pivots only on variables absent from other clauses. Then apply input unit propagation and repeat. Compare the size and memory of the remaining connected systems to the existing matrix limit.
2. On the 41 also rich in gate definitions, combine two equations only when a verified gate equivalence cancels another variable. Count new units and binary clauses beyond ordinary propagation and gate merging. Stop if none survive.

### 8. Conditional equalities on triples · theory

**Measured.** On a triple without a complete XOR, two clauses differing in the signs of exactly two variables imply an equality or inequality conditional on the third. For instance `(¬g ∨ ¬a ∨ b) (¬g ∨ a ∨ ¬b)` give `g → (a=b)`. Count all distinct sign patterns on qualifying triples, once per pattern. Require at least 10% of clauses. For each signed guard separately, form a graph linking the related variables. Of 67 inputs, 41 have a connected component with at least three variables and 26 have pairs only. There are **no cycles** in these graphs. All seven edit-distance inputs have pairs only. [Relation checks](../log/patterns-2026-12-26/incidence.hpp), [results](../log/patterns-2026-12-26/incidence.tsv) [`guarded_clauses`, `rel.max_component`, `rel.cycles`].

**Default and peers.** The documented gate merging and XOR checks do not report combinations of two conditional equality graphs. [Clausal congruence closure](https://cca.informatik.uni-freiburg.de/papers/BiereFazekasFleuryFroleyks-SAT24.pdf) merges equal outputs of equivalent gates. Here a relation may hold only under a guard. Relaxed_LCMDCBDL_SCAVEL01 answered `edit_distance035_393` in 126.821 seconds. CaDiCaL_rp needed 338.421 for `HCP-470-420` and glucose-reboot 425.967 for `rubikcube701-sc2017`. [README](../solver/13-kissat-rs/README.md), “Function recovery”, “The parity engine”, “Memory requests” [`congruence`, `gauss`, `d96.67`, `d96.70`].

**First tests.**

1. On the 41 with paths, compare two guards sharing endpoints. If one implies `a=b` and another implies `a≠b`, exclude their conjunction. Count pairs that a single failed-literal test, a propagation trial ending in conflict, misses. Check each implication against the original clauses.
2. On the 26 with isolated pairs, combine each with **unconditional** binary implications. If `g` forces two equal values and the implications force opposite values under `g`, derive `¬g`. Count facts beyond direct propagation from `g` before considering a proof implementation.

### 9. Positive rows with a central variable · theory and preprocessing

**Measured.** For a positive row of 3–512 distinct variables, a centre is one member excluded by negative binaries from every other member. Require at least ten such rows missing some other pair, coverage of at least a quarter of occurring variables by all centred rows, and coverage below a tenth by complete cliques. In `(a ∨ b ∨ c) (¬a ∨ ¬b) (¬a ∨ ¬c)`, `a` is exactly the negation of `b ∨ c`. Both `b` and `c` can be true. Treating this as exactly-one would be unsound. Of 35 U, 29 have an unsatisfiable label. [Clause counts](../log/patterns-2026-12-26/incidence.tsv) [`star_weak`, `star_vars`, `exact_vars`].

**Default and peers.** The solver merges equal gate outputs and can enumerate assignments to a small set of circuit inputs. The combination of many centres with parity and high decision counts has no separate test in those studies. Kissat_MAB_prop refuted `hash_table_find_safety_size_23` in 191.483 seconds, Kissat_sc2021_sat refuted `bvsub_12973.smt2` in 555.709 and CaDiCaL_sc2021 refuted `string_compare_safety_cbmc_unwinding_940` in 1,241.55. [Clausal congruence closure](https://cca.informatik.uni-freiburg.de/papers/BiereFazekasFleuryFroleyks-SAT24.pdf) gives a baseline for merging definitions. [README](../solver/13-kissat-rs/README.md), “Function recovery”, “Theory engines”, “Memory requests” [`congruence`, `structenum`].

**First tests.**

1. On 76, substitute centres with identical input sets in an offline copy, retaining polarity. Count additional parity equations reduced to binary implications after also propagating units. Discard changes already made by the default gate check.
2. On the 25 with parity, both preprocessing limits and many decisions per conflict, test whether shrinking learned clauses loses useful gate literals. Shrinking replaces several literals at one decision level by a common antecedent. Compare the existing switch with the default under equal work. All ten U in this intersection have public refutations within 1,800 seconds. The intersection was selected after seeing results. Use the 15 H as regression controls and test transfer across its four family labels. [`shrink`]

### 10. At least nine clauses in ten are binary · preprocessing and search

**Measured.** Require `10 × binary ≥ 9 × clauses`, including mixed signs. A pair of implications `(¬a ∨ b) (¬b ∨ c)` lets `a` force `c`. Negative pairs instead often forbid value combinations. These have different effects even at the same binary fraction. Of 102 inputs, 25 also have many explicit domains and seven have the disjoint rows of pattern 3. All eight fast U here have satisfiable labels. [Intersections](../log/patterns-2026-12-26/slices.tsv).

**Default and peers.** The solver already eliminates variables by resolution, probes literals by temporarily assigning them and propagating, and introduces auxiliary variables for repeated clause blocks. Elimination did some resolution work on 100 of 102 and seven report a block rewrite. [Preprocessing in SAT Solving](https://fmv.jku.at/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf) covers implication graphs and elimination. The prior comparison did not test elimination by the number of distinct row neighbours lost. lstech_maple solved `sp5-26-19-una-nons-tree-noid` in 23.68 seconds, hCaD-bva solved `case6.normalised` in 69.69 and Kissat_MAB-HyWalk solved `grid-color-12-14-10-cb` in 27.61. [README](../solver/13-kissat-rs/README.md), “Blind spots”, “Fast variable elimination before the search”, “One round of variable addition” [`eliminate`, `factor`, `factortwin`, `d96.115`].

**First tests.**

1. On 102, sample variables proposed for elimination. Count connections to new rows introduced by their resolvents per variable removed. Compare that measure with simple clause growth and, where available, saved runs without elimination.
2. On the 45 also showing many short intervals between conflicts, collapse mutually implying literals, then count how many distinct domain values are reached within two binary implications. Replay a sample without the redundant direct edges. Count extra implications traversed and changed first conflicts before a timed trial.

### 11. At least half the clauses have four or more literals · preprocessing

**Measured.** A long clause in this test starts at length four. It can be the entire encoding of a forbidden tuple or one part of a large disjunction. For `(a ∨ b ∨ c ∨ d)`, if assuming `¬a,¬b` propagates a conflict, `(a ∨ b)` suffices. This is vivification, shortening a clause by propagation. On `Kakuro-easy-132-ext.xml.hg_8` all 12,705,984 long clauses have length four. On `PRP_200_100` the maximum is 100. Of 37 U, 25 have a satisfiable label.

**Default and peers.** The solver already vivifies. Its probing counter also includes other work. The saved totals cannot show whether literal order in the long clauses helps. [Revisiting Clause Vivification](https://ceur-ws.org/Vol-4008/POS_paper05.pdf) studies ways to select and shorten clauses. Relaxed_LCMDCBDL_BLB needed 346.884 seconds on the first example and hKissatInc-unsat 382.649 on the second. hCaD_psids solved `sted12a_0x1e1-67` in 12.90. BreakID-Kissat refuted `bphp_p23_h22.sanitized` in 0.220. The project's row symmetry option already handles that last case. [README](../solver/13-kissat-rs/README.md), “Work clock”, “Lexicographic ordering of interchangeable rows”, [earlier comparison](blind-spots.md) [`vivify`, `structsymlex`].

**First tests.**

1. On 58, sample equally many clauses per length. Try their written literal order and decreasing binary implication degree. Compare clauses shortened per thousand propagations and check every shorter clause by propagation.
2. On the 13 also showing frequent conflicts, group clauses by all but one literal. A shared disjunction `R` in `(R ∨ x) (R ∨ ¬x)` implies `R`. Count such resolvents still absent after ordinary simplification. Reject any increase in clause volume before testing them in search.

### 12. Two structure checks reach their limits · preprocessing

**Measured.** Both the odd-pairing check and the check for implied binary exclusions report the same stop status. The former seeks a set that must have both even and odd size. The latter probes for exclusion pairs implied by several clauses. For 136 formulas both exhaust a work budget, including 94 where both stop during probing. For 84 both report overflow at the input-size cutoff. The latter all have over ten million clauses. This gives 220 inputs, 129 U. A stopped test gives no evidence that a constraint is absent. [Saved statuses](../log/patterns-2026-12-26/runs.tsv) [`structpair`, `structexcl`, `limit`, `overflow`].

**Default and peers.** On `14pipe_q0_k` both stop in probing. kissat_bonus took 460.899 seconds. On `spg_420_350` pairing stops while forming sets and the other test while probing. On `vlsat2_702_14170` both hit the size cutoff. The [preprocessing survey](https://fmv.jku.at/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf) describes probing and its costs. Existing plans cover sharing rows and reading large inputs during parsing. The overlap of the two sets of actual propagation trials is still unknown. [README](../solver/13-kissat-rs/README.md), “The pairing pass”, “Implied ‘not both’ clauses for the matching pass”, “The time before the search” [`d96.74`, `d96.88`].

**First tests.**

1. On 94, reconstruct the first bounded sequences of assumed literals offline. Count identical assumptions on identical clause sets and root assignments. Cache a propagation result only under those conditions. Measure potential savings after the cost of identifying duplicates.
2. On 84, use the existing input header and the sampled row density to estimate whether a small required subset can already contradict the formula. Test bounded subsets offline and count verified contradictions per megabyte. A partial formula can witness a contradiction. A model of it says little about the full input.

### 13–15. How search spends its work

**Measured.** I divided the saved solver totals by conflicts for the 485 runs with at least one reported conflict. Eleven H with zero were left out of these three predicates. A tick is the solver's deterministic unit of work. The work field also charges variable elimination. Whole-run ratios can include simplification. An average of 2,000 propagations per conflict need not mean that any one decision caused 2,000 propagations. [Medians](../log/patterns-2026-12-26/slices.tsv), [README](../solver/13-kissat-rs/README.md), “Work clock” [`workclock`].

| Test | Median propagations per conflict | Median decisions per conflict | Median work per conflict |
|---|---:|---:|---:|
| All 485 | 606 | 4.64 | 5,559 |
| Many propagations | 4,547 | 11.14 | 20,986 |
| Many decisions | 1,838 | 21.00 | 8,617 |
| Frequent conflicts | 91 | 1.87 | 2,265 |

#### 13. At least 2,000 propagations per conflict · search

**Measured.** On 107 runs the propagation total is at least 2,000 times the conflict total. Of these, 99 also hit the two structure limits. `6g_6color_366_050_04` averages 2,946, `reconf10_42_queen20_4_0961` 7,310 and `hash_table_find_safety_size_23` 193,815. Their fastest public times were 9.57, 184.25 and 191.48 seconds, by MapleCaDiCaL_LBD-990_275, Cadical_ESA and Kissat_MAB_prop respectively.

**Default and literature.** Watched literals restrict which clauses propagation must examine when a literal becomes false. [Prioritised unit propagation](https://ceur-ws.org/Vol-3545/paper2.pdf) tests visiting selected clauses first. The default reports propagation totals and separate work for search and probing. The totals do not measure visits saved by an alternative order. [README](../solver/13-kissat-rs/README.md), “Work clock”, “Memory” and “Blind spots” [`search_ticks`, `probing_ticks`].

**First tests.**

1. On 107, compare counters at two equal-work checkpoints and the saved exit. Test whether the high ratio persists after initial simplification. Measure the cost of a different propagation order only where search work remains high.
2. On the 29 also rich in centred rows, replay partial assignments offline. Visit binary implications first, then unsatisfied gate definitions, and compare to file order. Count clause visits to the first conflict and verify identical closure on consistent assignments.

#### 14. At least ten decisions per conflict · search

**Measured.** The 135 include 63 above the propagation threshold. For example `spg_420_350` averages 18.94 decisions per conflict, `SC23_Timetable_C_488_E_50_Cl_33_D_6_T_50` 22.78 and `6g_6color_366_050_04` 10.13. Their fastest entrants were kissat_gb, AMSAT_ and MapleCaDiCaL_LBD-990_275 in 44.01, 81.52 and 9.57 seconds. A high ratio may accompany either a long consistent assignment or repeated rebuilding of the same assignment.

**Default and literature.** A restart backtracks while retaining learned clauses. The solver already alternates search modes with different restart schedules. [Experiments on restart policies](https://ijcai.org/proceedings/2007/373) compare schedules. The recorded exit counters cannot distinguish decisions repeated after restarts from new ones. The project has controls that change the restart schedule or only the random stream from the same search state. [README](../solver/13-kissat-rs/README.md), “Choosing between focused and stable search”, “What the solver decides on, by role”, the policy controls [`SAT_POLICY_BRANCH`, `regime`].

**First tests.**

1. On 135, check whether early decision ratios predict the late ones. For stable cases compare the existing shorter and longer restart schedules with a change of random stream alone from the same checkpoint. Count decisions, conflicts and checked answers under equal work.
2. On the 27 also reporting cardinality structure, compare demand-row coverage before and after simplification. Check whether a decrease precedes repeated decisions using existing assignment samples. Stop if sampling cannot establish this or a change of seed has the same effect.

#### 15. At least ten million conflicts and at most 200 propagations per conflict · search

**Measured.** Of 97, 45 also have mostly binary clauses. The six fast U all have satisfiable labels. `grid-color-12-14-10-cb` had 34.2 million conflicts and 126 propagations per conflict. `case6.normalised` had 16.2 million and 78. `rbsat-v760c43649gyes7` had 25.9 million and 128. The fastest entrants were Kissat_MAB-HyWalk, hCaD-bva and CaDiCaL at 27.61, 69.69 and 116.36 seconds. The five conditional contradictions also meet the threshold. A high conflict count alone cannot separate a missing counting argument from difficulty finding a model.

**Default and literature.** Conflict analysis derives a learned clause from a conflict and the reasons for assignments. The default shrinks some learned clauses and periodically deletes others. [Audemard and Simon](https://ijcai.org/proceedings/2009/74) score learned clauses by the number of decision levels they contain. Whether frequent short conflicts predict useful retention here remains open. [README](../solver/13-kissat-rs/README.md), “Blind spots”, “Re-learned lessons and when a copy is safe”, policy controls [`shrink`, `reduce`].

**First tests.**

1. On 97, compare existing more and less frequent learned-clause deletion schedules from a common checkpoint. Measure repeated conflicts and work to a checked answer. Use a changed random stream as control. Do not assume that fewer deletions help.
2. On the six fast U, check the default on fresh seeds before running any switch. Compare model frequency with the other eleven fast satisfiable U. A high success rate would lower the priority of a special search change.

## Blind spots in the public results

**Measured.** I chose two minutes for “in seconds” and seven entrants within 1,800 seconds for “many”. Both tests must hold for the same formula in a single year. This keeps the size of the supporting group separate from how fast the very fastest solver was. The table shows **every** entrant within 120 seconds, in seconds, rounded to two decimals. The middle column gives the counts within 120 and 1,800 seconds. [All names and exact times through 5,000 seconds](../log/patterns-2026-12-26/fast.tsv).

| Year | Formula | Entrants at 120 / 1,800 s | Entrants within 120 s |
|---|---|---:|---|
| 2021 | `ktf_TF-4.tf_4_0.06_52` | 1 / 24 | `Relaxed_LCMDCBDL_SCAVEL01` 44.04 |
| 2021 | `ktf_TF-8.tf_4_0.06_109` | 2 / 33 | `CaDiCaL_sc2021` 20.57, `lstech_maple` 24.09 |
| 2021 | `puzzle34_sat` | 2 / 20 | `CaDiCaL_PriPro_no_bin` 87.73, `CaDiCaL_PriPro` 88.04 |
| 2021 | `sp5-26-19-una-nons-tree-noid` | 1 / 7 | `lstech_maple` 23.68 |
| 2021 | `spg_420_350` | 7 / 39 | `kissat_gb` 44.01, `kissat_cf` 45.59, `kissat_crvr_gb` 46.99, `kissat_bonus` 58.25, `MapleSSV` 96.11, `Kissat_sc2021_sat` 104.20, `Relaxed_LCMDCBDL_SCAVEL01` 110.36 |
| 2021 | `sted12a_0x1e1-67` | 1 / 7 | `hCaD_psids` 12.90 |
| 2021 | `sted3_0x0_n201-239` | 2 / 27 | `Kissat_MAB` 18.70, `kissat_crvr_gb` 45.84 |
| 2021 | `sted5_0x0_n90-157` | 2 / 30 | `kissat_crvr_gb` 34.81, `CaDiCaL_Stability_HC` 92.40 |
| 2021 | `sum_of_3_cubes_51_bits_80` | 7 / 20 | `ParaFROST` 54.88, `Relaxed_LCMDCBDL_SCAVEL01` 55.66, `hKis_unsat` 62.27, `kissat_crvr_gb` 67.78, `kissat_cf` 73.02, `lstech_maple` 108.24, `hKis` 117.83 |
| 2021 | `vlsat2_702_14170` | 2 / 28 | `kissat_crvr_gb` 17.36, `cms_expV_gbL` 67.40 |
| 2022 | `grid-color-12-14-10-cb` | 1 / 9 | `Kissat_MAB-HyWalk` 27.61 |
| 2022 | `grid-color-12-14-14-cb` | 3 / 25 | `kissat-els-v3` 41.40, `LStech-Maple-HyWalk` 62.26, `LSTech_Maple` 102.27 |
| 2022 | `grid-color-14-14-2-cb` | 2 / 10 | `kissat-els-v4` 71.51, `LStech-Maple-BandSAT` 73.64 |
| 2022 | `reconf10_145_queen6_2` | 1 / 38 | `CadicalReorder` 60.45 |
| 2023 | `6g_6color_366_050_04` | 3 / 8 | `MapleCaDiCaL_LBD-990_275` 9.57, `tabularasat-1.0.0` 95.09, `AMSAT_` 113.03 |
| 2023 | `SC23_Timetable_C_488_E_50_Cl_33_D_6_T_50` | 1 / 22 | `AMSAT_` 81.52 |
| 2024 | `case6.normalised` | 1 / 7 | `hCaD-bva` 69.69 |
| 2024 | `rbsat-v760c43649gyes7` | 1 / 12 | `CaDiCaL` 116.36 |

**Measured sensitivity.** Requiring seven answers **all** within 120 seconds leaves only `spg_420_350` and `sum_of_3_cubes_51_bits_80`. The first is the only refutation among the 18. Four other U reached 120 seconds with fewer than seven answers by 1,800. These were `sp5-26-19-bin-nons-tree-noid` (lstech_maple 98.923), `bphp_p23_h22.sanitized` (BreakID-Kissat 0.220), `pcmax-scheduling-m35-32274-371389-SAT.sanitized` (hKis-bva 105.902) and `x9-12014.sat.sanitized` (kissat-sc2024 29.402). Moving the first threshold to 130 seconds with seven entrants adds three U. They are `spg_330_400` (Maple_simp21 120.882), `edit_distance035_393` (Relaxed_LCMDCBDL_SCAVEL01 126.821) and `FmlaImplyChain_3_7_7.sanitized` (IsaSAT 129.357). [Sensitivity counts](../log/patterns-2026-12-26/slices.tsv), [full times](../log/patterns-2026-12-26/competition.tsv).

**Prior measurement.** The [2021 screen](../log/blindspot21-2026-12-26/NOTES.md) used the stock configuration, which disables project extensions and restores the reference solver's settings. On 23 listed formulas it found three models at 1,200 seconds. These were the sum of cubes above in 197.6 seconds and `edit_distance025_449` and `edit_distance025_448` in 366.8 and 924.1 seconds. In another comparison one Stedman formula succeeded with stock settings, another with only the reference variable-addition settings. The same study found large differences between releases on one cellular automaton. One seed does not isolate a cause. The [previous three-year comparison](blind-spots.md) used a different requirement of repeated failures. Its sample and local panel totals therefore differ from this report's.

## Ranked shortlist

**Judgment.** I ranked a checked set of premises above a correlation, then considered distinct U, the chance of a short checkable proof, support across generators and the cost of the first test. Counts overlap. Eligibility for a test is not a prediction of how many answers it will gain.

| Rank | First question | Reach H/U | Reason |
|---|---|---:|---|
| 1 | Can the cancellation proof be checked? | 0/2 | Smallest complete argument. It tests the proof rules needed next. |
| 2 | Can full columns activate the next system? | 0/3 | All clauses for a second contradiction are present. The largest has 567,840 conditional pairs, so checking cost matters. |
| 3 | Can the colour bound be certified? | 4/5 | Largest set of direct contradictions. One generator and proof translation are the risks. |
| 4 | Which fast public answers persist as misses? | 0/18 | Separates seed dependence from recurring failures before trying several options. Ten are from 2021. |
| 5 | Does keeping one true member of each disjoint row help? | 5/2 | Sound reduction across two families. Both U have fast peer models. The cheaper substitution test failed on both. |
| 6 | Does shrinking lose useful implications on the parity and gate intersection? | 15/10 | Four families, ten public refutations. Selected after inspection. The switch and controls already exist. |
| 7 | Do the extra double-counting clauses help on dense binary domains? | 4/6 | Strong propagation on some runs, three fast peer models. The existing full comparison covered later tracks. |
| 8 | Do intersections of demand rows force new literals? | 6/45 | Broadest theory test here. The number of useful intersections is unknown. Start with the eight team-formation inputs. |

## Not new

**Documented scope.** I checked the [solver README](../solver/13-kissat-rs/README.md), the [original structure map](structure-map.md), [follow-up](structure-map-followup.md), [remaining work](structure-map-remaining-work.md), [blind spots](blind-spots.md), [proof-core study](core-measure.md), [project decisions](../CLAUDE.md) and the open tasks. A proof core is the subset of clauses used by one refutation. Its size alone cannot establish how cheaply that refutation can be found.

1. Matching, proof of implied exclusions by unit propagation, and the current work on a tight Hall set are already covered. A tight Hall set consists of rows whose available columns number exactly as many as the rows. The present proposal derives **guard units from occupied columns** and verifies a second system. The disjoint-row proposal is valid even when some original models contain two true row members. See “The matching pass” and “Implied ‘not both’ clauses for the matching pass” [`structmatch`, `structexcl`, `structmatchtight`, `d96.52`, `d96.88–90`].
2. The bounded cutting-planes helper, recovered cardinality requirements, clique covers and sums over two partitions already exist. A general linear relaxation, which allows fractional variable values, and reading cardinality networks by propagation have tasks. The cache cost model and fixed map seed change accounting or reproducibility. Neither adds a constraint. See “Theory engines”, “Counts as rows”, “The double-counting pass”, “The same work in every run” [`structplanes`, `carddemand`, `carddemandcover`, `structdouble`, `d96.54`, `d96.56`, `d96.123.7`, `d96.123.11`].
3. The project already rewrites equal literal neighbourhoods. Longer clauses and later simplification rounds have tasks. So do four-row exact-cover reductions on `case6.normalised` and its relatives, list-colouring reduction, binary value decoding and reading above the clause limit. The negative-triple test here groups **pairs** and counts disjoint savings. See “Twin blocks written with new variables” and [remaining work](structure-map-remaining-work.md) [`factortwin`, `d96.55`, `d96.61`, `d96.74`, `d96.81`, `d96.85–86`, `d96.92–93`].
4. Variable elimination on `6g_6color_366_050_04`, shrinking on three earlier refutations, row ordering on the binary pigeonhole input, and global changes to variable addition and search mode have prior results. Test a specific interaction against those controls. Keep all defaults unchanged. See “Blind spots”, “Choosing between focused and stable search”, “Fast variable elimination before the search” [`dhs`, `d96.50`, `d96.115`].
5. The parity engine already eliminates auxiliary variables of parity encodings under stricter conditions involving other clauses. The simple removal test here is a diagnostic. Copying learned clauses across repeated circuit frames and giving preference to selected variables were closed. The pyramid search and broad experiments with new short clauses from small subformulas have negative results. No proposal depends on reopening them. See “The parity engine”, “Re-learned lessons and when a copy is safe”, “The refined lean”, “Other ways to the pyramid's models”, “Solving small parts of a CNF separately” [`yv7`, `d96.14`, `d96.15`].

## Proposed beads

These are proposed measurements, filed on 27 December 2026 as children of the epic `SAT-playground-d96`, with one more of the orchestrator's: the 2021 and 2022 tracks on the stock path (`SAT-playground-d96.133`), which neither year has had. Each starts outside the solver. A negative result with a reproducible table or a rejected proof locating the first unsupported inference is useful. For paired experiments, use equal work and the same seed for each pair. Report wall time separately. Check every model on the original clauses and every claimed refutation with the repository's proof checkers. Keep the selection fixed before looking at any fresh result.

**Result of the orchestrator's item (2026-12-29).** The stock path on 2021 and 2022 (seed 0, 1,800 s) answers 251 and 253 formulas, against the default's 263 and 302, with no contradiction. One of our steps, or the search at the root after a step's clauses, answers 44 of the 75 formulas that only the default answers. Of the 14 formulas that only the stock path answers, 10 have only the count engine or no step of ours acting; of the five of them already read at eight fresh seeds, only one stays behind. The table and the screen that follows are in the solver README, "The stock path on the 2021 and 2022 tracks".

### 1. Certify cancellation across conditional positive rows

Bead `SAT-playground-d96.125`.

An at-most-one set whose members imply the same positive row contributes at most the number of true literals in that row. Summing these bounds leaves a required positive row with sum at most zero on two timeouts. Generate a pseudo-Boolean proof from clause indices, independently of variable order. **Acceptance** requires a table for the seven-clause example and both inputs giving the first failed proof step or the checker's acceptance, proof size, time and memory. Include the six missing-premise controls. [`conditional.tsv`, `kind=cancel`]

### 2. Use saturated columns to activate a second set of rows

Bead `SAT-playground-d96.126`.

If disjoint required rows fill all available columns, every column is occupied. A common implication of its members then forces a guard true. This can activate another row and simplify conditional exclusions, leaving one fewer column than rows. **Acceptance** requires a proof experiment on a two-row toy and all three measured inputs, reporting verified guard units, checked exclusions, final bounds, proof size and time, and the result of the 15 missing-premise controls. Compare with the exclusions already obtained by tight Hall reasoning. [`conditional.tsv`, `kind=activate`, `d96.52`]

### 3. Check proofs of a recursive colour lower bound from binary exclusions

Bead `SAT-playground-d96.127`.

The clauses already contain one edge followed by eight or nine Mycielski expansions on nine formulas. The checks recover the order of colours from forbidden pairs even after variable renaming. First translate the five-cycle argument into proof steps supported by the repository, then measure the size of one additional layer before expanding the full recursion. **Acceptance** requires a checker result or a precise unsupported inference on the toy, per-layer size and checking cost where available, and recovery counts on nine positives and eight controls under fresh permutations. Include a test that deletes a required pair. [`colour.tsv`, `alignment.tsv`]

**Result (2026-12-29): checked on all nine.** A script writes a VeriPB proof of the colour bound from the input file alone, with no search: 217,367 lines on M_10 and about 700,600 on M_11. VeriPB and the proof gate accept all nine, the gate in 14 to 18 s and 92 to 93 s. The hint clauses are not used. Partial hint groups that break the colour symmetry are deleted first: 0 to 36 clauses, checked by RUP except on hints-7 to -9. The structure is read right from 45 of 45 renamed copies, and 40 of 40 control copies are declined. Each of six one-clause deletions makes the reading decline. VeriPB rejects four of the proofs written anyway and rightly accepts two, where hint clauses imply the missing clause. In 2021 to 2025 the argument, and its general form, reach only this generator's ten files. Not built; whether to build it is the owner's call. Solver README, "The Mycielski colour bound as a checked proof"; `log/mycielski-2026-12-29/REPORT.md`, not in the repository.

### 4. Separate seed dependence from repeatable fast public answers

Bead `SAT-playground-d96.128`.

Seventeen of the 18 fast public answers are models. A single timeout gives little information about the probability of finding them. Reuse any matching default runs, then measure eight unused seeds per formula with a fixed work allowance from its original run and an explicit wall limit. **Acceptance** requires a per-formula table of checked answers, timeouts, work to answer, work lost to time limits and paired outcomes against the stock configuration on persistent misses. Keep the lone refutation separate and record the full stock settings used. [`fast.tsv`, `fast=1`]

**Result (2026-12-28).** At seeds 101 to 108 and 1,800 s, the default answers 16 of the 18 formulas at one seed or more: 67 of 144 runs, against the stock path's 71. No run gave a contradiction, and all 138 answers were confirmed. The runs had the 1,800 s wall limit only, without a work allowance. `vlsat2_702_14170` and `sted12a_0x1e1-67` were not answered in any of the 16 runs. The table and the next runs are in the solver README, "Fresh seeds on the 18 formulas that entrants answer fast".

### 5. Add blocked exclusions to disjoint positive rows

Bead `SAT-playground-d96.129`.

On seven inputs, deleting surplus true row members preserves a model. The resulting exactly-one restriction has a different justification from forced exclusions on tight Hall sets. Check a proof of the additional pairs and a linear-size encoding on toys, then generate both versions offline. **Acceptance** requires clause growth, work, checked models and per-seed outcomes for original, pairwise and linear versions on all seven, with elimination on and off. Report separately whether either version adds anything on the two timeouts beyond disabling elimination. [`substitution.tsv`, `eliminate`]

### 6. Test learned-clause shrinking on gate and parity formulas

Bead `SAT-playground-d96.130`.

Ten timeouts with both kinds of clauses, two preprocessing limits and many decisions per conflict all have competition refutations inside 1,800 seconds. Earlier work identified shrinking as a cause on other refutations. Freeze this 25-formula selection and compare the existing switch against default across fresh seeds before looking for a narrower rule. **Acceptance** requires paired work and checked refutations by family on the ten timeouts and 15 hard controls, including losses and seed variation. Check whether an early counter sample would have selected the same runs. [`slices.tsv`, `xor centre limits decisions`, `shrink`]

### 7. Measure the effect of double-counting clauses on dense binary domains

Bead `SAT-playground-d96.131`.

Ten inputs combine those additional clauses with explicit domains, mostly binary clauses and frequent conflicts. The nine grid inputs include six timeouts and three fast public models. Compare the existing option both ways at fresh seeds, reusing the earlier paired comparison where it applies. **Acceptance** requires a table of clause additions, forced literals, checked models and paired work for all ten, showing the separate result for the other generator. Report whether the effect of changing the option exceeds that of changing only the seed. [`slices.tsv`, `handed binary domains short`, `structdouble`]

### 8. Bound the intersection of two cardinality requirements during search

Bead `SAT-playground-d96.132`.

A capacity bound on the union of two sets can force a minimum number of shared true literals. The solver already checks individual requirements and has 51 inputs with such rows. Start with the eight team-formation formulas and replay partial assignments against the original CNF, the existing single-row bounds and the added intersection bound. **Acceptance** requires counts of extra forced literals and conflicts, the number of pairs tested, time and memory, and a checked derivation for each distinct type of gain. If the first eight give no gain, report that before widening the sample. [`slices.tsv`, `demand`, `carddemandcover`]

**Measured 2026-12-29: no gain on the first eight.** The intersection bound forces nothing beyond the single-row bound at the root, and nothing in 32,768 states recorded from the solver's own search. The reason is exact. With every literal in at most one at-most-one constraint, the pair's slack equals the two single slacks added, minus the number of free at-most-one constraints holding a literal only one row has and a literal only the other has. None of the 12,907 pairs of rows sharing a literal has such a constraint, and unit propagation adds no exclusion that could form one. The single-row bound, which the solver checks only at the root, forces a literal the root does not force in 899 of the states and refutes 52; its effect on the search was not measured. Solver README, "The intersection of two cardinality constraints, on eight team-formation formulas"; `log/intersect-2026-12-29/REPORT.md`.

## Reproduction and limits

1. **Stored evidence.** From [the measurement directory](../log/patterns-2026-12-26/), run `taskset -c 0-11 python3 -B roster.py` and the same command with `evidence.py`. The roster pins the digest of the supplied input. Extraction checks the run counters, result, year membership, entrant counts and competition aliases. The source is the logged result of each track. No database lookup is needed.
2. **Clause measurements.** The saved [incidence table](../log/patterns-2026-12-26/incidence.tsv) suffices for the summaries. For a full repeat use [the scan](../log/patterns-2026-12-26/scan.py) with `FRESH=1`, then [conditional rows](../log/patterns-2026-12-26/conditional.py), [colouring](../log/patterns-2026-12-26/colour.py), [alignment](../log/patterns-2026-12-26/alignment.py) and [blocks](../log/patterns-2026-12-26/blocks.py). Two complete scans agree on every common counter. The block census was repeated after correcting its handling of clause boundaries. It agrees with the full scan on the number of negative triples for each of its 51 inputs. The temporary C++ programs count incidences. No solver build is involved.
3. **Tables and checks.** Run [classification](../log/patterns-2026-12-26/patterns.py), [value substitution](../log/patterns-2026-12-26/substitution.py), [intersections](../log/patterns-2026-12-26/slices.py), then [validation](../log/patterns-2026-12-26/verify.py). For a long measurement use a fresh user service name, absolute paths and a log in the measurement directory. For example, with the working directory set to that directory, the following repeats the scan.

```bash
here="$PWD"
systemd-run --user --unit="pattern-scan-$(date +%s)" --collect \
  --working-directory="$here" --setenv=FRESH=1 \
  --property="StandardOutput=append:$here/repeat.log" \
  --property="StandardError=append:$here/repeat.log" \
  /usr/bin/taskset -c 0-11 /usr/bin/prlimit --as=17179869184 --core=0 -- \
  /usr/bin/python3 -B "$here/scan.py"
```

**Limits and decision.** The clause predicates are sufficient tests and may miss other encodings. The colour-order experiment used one permutation and preserved row order. The timeouts are censored at the budget, so they give no eventual solution time. No new proof has passed the solver's checking procedure in this study. I recommend starting the first two proof experiments and the fresh-seed comparison, then using proof size and the number of repeated misses to decide what to implement. No solver change or default decision is requested now.
