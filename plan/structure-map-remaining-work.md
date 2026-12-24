# Remaining structure-map work for SAT benchmarks

Which constraints can solver 13 already use, and which hard benchmarks still need a reader, an inference, or a change to the search? This handoff covers scheduling, exact cover, graph and design problems, and circuit and software verification. Each experiment names its benchmark family and the check needed to interpret its result.

1. The structure survey was checked against the later experiments and the live Beads tracker. Beads is the source of truth for status. `d96.N` abbreviates `SAT-playground-d96.N`.
2. The follow-up examined 31 formulas in five groups. Of those, 26 timed out in both of the historical 1,800-second default runs. The follow-up produced two checked golfer models, one checked station model by extending a saved run, and a clause-checked break bound. Those results come from clause checks, constructions and the saved run.
3. The five implemented changes and their release work are recorded below before the open experiments. Evidence from the original CNF takes precedence when an earlier report or bead has stale results.
4. Corrected on 2026-12-23 against the full run of 2026-12-22 (seed 0, 1,800 seconds a run; 996 of the 1,146 different formulas of 2023 to 2025 solved, 150 left) and the measurements of 2026-12-21. "Solved" and "open" below refer to that run. Two families among the 150 have no item here: ten `PRP` production-planning formulas and six Bel's Pyramid formulas (`bp4`, `bp5`).

## A four-team break budget

A break is two consecutive home games or two consecutive away games for one team. Let `h[a,r]` mean that team `a` is home in round `r`, and let `b[a,1]` mark its first possible break. The clauses `(b[a,1] ∨ h[a,1] ∨ h[a,2])` and `(b[a,1] ∨ ¬h[a,1] ∨ ¬h[a,2])` force `a` to alternate when `¬b[a,1]` holds. A fixture with `a` hosting `c` in round `r` implies `h[a,r]` and `¬h[c,r]`.

| Step | What follows |
|---|---|
| Give two teams the same first venue and set all their break literals in a half to false. | The two teams have the same venue in every round. Unit propagation falsifies all fixture literals between them, conflicting with the clause that requires their fixture. |
| Apply this for both possible first venues. | At most two of four teams can go without a break in that half. At least two breaks are required. |
| Add the bounds for the two halves. | At least four breaks are required, so a counter limiting the season to three breaks gives a refutation. A budget of four is tight and the bound alone gives no verdict. |

The same check on the original fixture and counter clauses gave the bounds below. The 3,588 venue exclusions were checked by reverse unit propagation (RUP), which assumes the negation of a clause and looks for a conflict by unit propagation. The next experiment must put the bound and the counter together in a proof the repository checker accepts.

| Formula | Necessary breaks | Allowed breaks |
|---|---:|---:|
| `Break_unsat_14_23` | 24 | 23 |
| `Break_unsat_16_27` | 28 | 27 |
| `Break_unsat_18_31` | 32 | 31 |
| `Break_18_32` | 32 | 32 |
| `Break_triple_20_36` | 36 | 36 |
| `Break_20_72` | 36 | 72 |

## Implemented changes and release work

The five implementation beads are closed. The current source sets all five changes on by default. A cardinality constraint bounds the number of true literals. A tick is a unit of solver work. The default budget for a walk that recovers a table is 46 billion ticks, about 30 minutes on the measured host.

| Closed bead | What is implemented | Measured effect on the named families |
|---|---|---|
| `d96.47` | Recover binary exclusions by unit propagation and build at-most-one columns for matching. | The paired run gained one covering array and four mutilated chessboards. |
| `d96.48` | Bound both sides of a small cut after dropping the clauses across it. | The paired run gained `1-ZC-512-K-67`. |
| `d96.49` | Replace complete product blocks of clauses with definitions of fresh variables. | The paired run gained the `REGRandom-K4` formulas at levels 2 to 4. |
| `d96.51` | Use clique covers and recovered at-most-one constraints in the cardinality demand check. | The paired run gained two independent-set refutations, `dubois50-mis-99` and `urqh1c5x5-mis-103`. |
| `d96.87` | Swap assignments between rows of a two-way exactly-one table during local search. | The paired run gained seven social-golfer tables. |

The release work is closed as well.

| Closed bead | Result |
|---|---|
| `d96.104` | The paired run on the three tracks solved 1,016 of 1,169 entries with the five changes and 995 without them, with no contradiction. Of the 1,016 answers, 961 were confirmed. The checker did not finish the other 55 in its hour. |
| `d96.91` | The benchmark harness checks a refutation with `tools/twin_gate.py` when the run's own output says that clause blocks were rewritten, and every other refutation as before. |
| `d96.105` | All five changes are on by default. Under work limits the new default repeats the measured build on 100 of 100 formulas, and with the five options off it repeats the default before on 100 of 100. The proof of `ncc_none_21015` had no verdict after 7 hours 47 minutes. |
| `d96.98` | Fixed on 2026-12-23. A pass refutes the formula, its proof file cannot be finished, and the refutation is dropped. The XOR constraints read before that now go with it. Before the fix the parity engine used them with no proof stream, and the checker rejected the proof of a right answer. |

## Open scheduling and exact-cover experiments

An exact cover selects options so that each row contains exactly one selected option.

| Bead | Evidence and next check |
|---|---|
| `d96.76` | Export the per-half break proof on `Break_unsat_14_23` against the original CNF. Check the fixture clauses and the upper-bound counter in that proof. Use `Break_18_32` to verify the inference stops at a tight bound. |
| `d96.77` | After the venue and counter proof, test tight-budget propagation on `Break_18_32` and `Break_triple_20_36`. Each half must have exactly two teams with zero breaks, every other team must break exactly once, and the transition between halves has no break. Measure what unit propagation already forces and what the new constraints add. |
| `d96.78` | A mandatory-fixture odd cycle within an interval forces one break somewhere on the cycle. Identify eligible intervals and prove any sum uses disjoint break literals or accounts for overlap. Use `Break_20_72` to see whether an interval bound adds anything to 36. |
| `d96.56` | The break budget was recovered by a clause check, and rewriting it into a recognized counter alone produced no answer at 900 seconds. Ten times the reader's work limit was measured on 2026-12-21 on eight baseball, exam and sudoku formulas. The reader then takes 15,853 cardinality constraints on `sudoku-N30-28` where it took none, no further formula is answered in 1,800 seconds, and four refutations take 9 to 137 seconds longer. The limit stays as it is. What is left is a reader that uses propagation to identify candidates and checks the network before a cardinality bound counts as certified. No open formula is known that this reading alone would answer. |
| `d96.62` | RC2, a core-guided optimizer, reached no optimum in 600 to 900 seconds on the tested break and argumentation budgets. A core is a set of assumptions whose conjunction is inconsistent. Record the certified lower bound after each core and retain this approach only if the bound approaches the budget. The direct break proof has stronger evidence. |
| `d96.81` | Each of `x9-12001`, `x9-12014` and `case6.normalised` has 120 four-row blocks and 600 options. Each block chooses two opposite sides. With those choices fixed, a perfect matching pairs the active sides through shared options. Start with partial choices from the two `x9` models and check lost-side implications against clause propagation. The checker recovered two missing exclusions on `case6`. The shipped probing pass misses both because its selected rows omit literal 595. Check reading and completing the block before comparing search rules. |
| `d96.64` | Algorithm X, which branches on the exact-cover row with the fewest options, found no cover on `x9` or `case6` in 290 seconds. Test the block representation first, then compare any proposed decision rule with the default on the same budgets. The earlier decision-guidance bead `d96.14.4` was closed without measuring this rule inside the solver. The owner closed the work on guiding the solver's decisions on 2026-11-25, so a decision rule needs the owner's word first. |
| `d96.82` | Four cheap capacity bounds refuted none of the ten `pcmax` CNFs. On the 12-machine case, test whether subtracting other machines' reachable loads from the total forces placements after decisions. Recompute eligibility after each decision and compare with ordinary propagation. |
| `d96.83` | On the 19-machine problem, individual machines can reach 1,374 units against a 1,353-unit demand. Couple the machines by selecting one feasible job set per machine and covering each job once. Test a linear relaxation, which allows fractional selections, on the recovered problem. A refutation requires a certificate that covers every feasible job set. |
| `d96.84` | Test choosing the machine with the fewest remaining job sets on the tight 12-machine case after measuring the load intervals. Extend any assignment through the generator's auxiliary variables and verify the original clauses. |
| `d96.54` | Test a root linear relaxation over recovered scheduling sums and graph clique constraints in a script. The shipped clique cover already gives the same two bounds previously obtained by the relaxation. The useful result would be a new certified contradiction, with its exact certificate checked against the source constraints. |

## Open social-golfer, table and colouring experiments

| Bead | Evidence and next check |
|---|---|
| `d96.79` | One eight-week design yields models of `TableModel_output_8_4_8` and `TableSymModel_output_8_4_8` after relabeling. The checker accepted all 190,528 and 190,560 clauses. The swap moves now find models of both tables (1,106 and 970 seconds), so a design can only save time there. The open targets are the context formulas `8_4_8`, `8_4_9` and `8_4_10`, which need the reader of `d96.102` first. |
| `d96.80` | With `N` players, `p` players per group and `W` weeks, each player has `N − 1 − W(p − 1)` partners it never meets. On the two 18-player, eight-week tables this degree is one. The swap moves now solve both (65 and 236 seconds), so they serve as controls. The one open formula with degree one is the 32-player, ten-week context encoding, which needs `d96.102` first. Then sample partial schedules and count the facts or conflicts from the resulting perfect matching that ordinary propagation does not find. |
| `d96.102` | The four social-golfer context CNFs use partner relations and group-size counters. The shipped table walk declines them. Decode `ContextModel_output_6_4_6`, with six groups of four players for six weeks, and check the interpretation of each kind of clause. That gives a starting point for the 32-player construction and the unused-pair propagation test. |
| `d96.103` | The solver's apply-and-undo scoring ran at about 2,500 local-search steps per second on a 32-player table. The count-based prototype ran at about 300,000 steps per second. Profile `TableModel_output_8_4_8` with the present budget. Check that the new score agrees with apply-and-undo on every trial of the same short trace before comparing work per step or models found. Both 32-player tables are solved now, so a faster score saves time and gains no formula of the three tracks. |
| `d96.100` | The strict swap test admitted 13 social-golfer tables and declined 20 other table formulas in the earlier census. Compare swap and no-swap runs on `Break_18_32`, `Break_triple_20_36`, `vmpc_24`, `vmpc_28`, `em_8_4_5` and `em_11_3_4` under matched budgets. Record valid models and behaviour on controls before broadening the admission test. |
| `d96.101` | A subgraph mapping can use each target vertex at most once. A Hamiltonian successor table has forbidden entries. Prototype moves to unused columns and swaps that preserve the table entries on `SGI_30_70_27_50_3`, `SGI_30_80_26_70_4`, `HCP-446-105` and `HCP-529-420`. Verify models against the original clauses. |
| `d96.72` | Table swaps for social golfer are implemented. The remaining design-construction work overlaps `d96.79` and `d96.102`. Separately, test the lockchart group-3 design model with one finite-domain variable per key and 41 permitted patterns, and verify any model against the original design clauses. |
| `d96.61`, `d96.85` | Treat these as one station-repacking experiment. The saved assignment extends in reverse removal order and satisfies all 799,432 original clauses. The earlier failed check used a summary with no assignment lines. Repeat the full and reduced runs on `58-134003`. The single reduced timing was 380 seconds and the two full timings were around 900 seconds. Account for all incident clauses and root-false channels. After reproducing the result, test whether bounding the union of neighbours' blocked channels permits more safe removals. The default solves `58-134003` in 895 seconds, so this line can save time and gains no formula of the three tracks. |
| `d96.86` | The reduced station formula has five components, the largest with 730 stations. Check that the clause sets share no variable after root propagation. Time the largest component and the total solve, assemble the assignments, then reverse the removals and check the original formula. |

## Open reader, graph and proof experiments

A reader recovers a constraint from its CNF encoding. An at-most-one column is a set of literals of which at most one can be true. A Hall set here is a set of disjoint rows confined to the same number of such columns.

| Bead | Evidence and next check |
|---|---|
| `d96.99` | Overlapping triangles and sequential counters can produce valid smaller constraints while hiding the intended input set. Use the independent-set and school-timetabling toys to compare recovered inputs with the encoded ones. Measure the effect on the demand check before changing which constraints it trusts. |
| `d96.52` | On the two `sgen` formulas, adding the tight-Hall-set exclusions gave checked models at all three seeds. First certify the exclusions on a toy and the two original encodings. The argument combines cardinality inequalities. A census can then test how often valid tight sets occur in covering arrays, pigeonholes and timetables. |
| `d96.55` | Adding one literal per allowed value makes matching visible in binary encodings. The prototype reported UNSAT on rewritten `bphp_p23_h22`. A symmetry option also reported UNSAT on the original. Verify the definitions and the proof before measuring the rewrite on subgraph mappings and finite-domain scheduling. |
| `d96.88` | Implied-exclusion probing often spends its budget without completing. First test reusing the matching rows and giving probes a share of the limit. Report reader work on large controls and retain the proof-checked covering-array and chessboard refutations. |
| `d96.89` | Some row literals have partners only through implication. Recover a second set of candidate rows after probing in a script. Require a new certified shortage on an actual graph or covering formula before adding a second pass. |
| `d96.90` | The implied exclusions go to the matching check today. On a chessboard or graph formula left open by matching, append independently checked exclusions and test the counting and demand checks by themselves for an additional refutation. |
| `d96.92` | Short-clause blocks work on `reg-n`: all nine formulas of that family are solved now, in 7 to 92 seconds. So first run the report-only reader at clause sizes 4 and 5 over the open formulas and synthetic block controls. Record the number of additional blocks and the time and memory spent finding them. Go on only if a formula that is still open has such blocks. |
| `d96.93` | The block reader runs before Kissat's first variable-addition round. Take a clause snapshot after elimination or substitution on relevant modified pigeonhole formulas. Count worthwhile new blocks before proposing inprocessing, which is simplification during search. |
| `d96.74` | The structure stage skips formulas above 10 million clauses. Raising that limit was measured on 2026-12-21 on the 49 hard formulas above it. No pass answers any of them. Two refutations are lost (`oisc-subrv-and-nested-15`, `oisc-subrv-sll-nested-15`), because the stage asks for about 14 GB, is refused, and the control split then has no formula. The limit stays. What is left is a count of short clauses or a cardinality reader that runs while the file is read. Record bytes retained, work and constraints recovered. |
| `d96.94` | On `1-ZC-512-K-65` the reader substitutes a counter auxiliary for a vertex. Verify the equivalence over the original clauses and check that the split still counts that vertex and retains its incident edges. Then test whether the two side bounds of 32 close the threshold of 65. |
| `d96.95` | A parts proof that embeds all helper lines in the arithmetic proof can take tens of minutes to check. Try the split proof's clausal layout on `1-ET` and compare proof acceptance, size and checking time. A helper is a subordinate SAT solver used to bound one part. |
| `d96.96` | On `1-ZC-512`, a permutation maps the two sides. Check the map on all retained clauses and counted literals before using a renamed proof. Measure solver work saved and check both copies of the proof. This is mainly useful if it changes a larger outcome. |
| `d96.97` | Layer boundaries on `1-ZC-1024` leave sides of 386 and 637 vertices. First estimate a balanced cut through the middle layer and bound the omitted edge count. Measure helper work for that cut before proposing a new search for cuts. |
| `d96.57` | Symmetry breaking on a `1-ZC-512` half gave a refutation in 19 seconds, with the symmetry step still uncertified. Check that each permutation preserves the edges and counted literals. Certify the lex-leader constraints, which keep a smallest representative under the permutations, before claiming the `K-63` or `K-64` results. Whole-formula symmetry breaking already timed out. |
| `d96.65` | Sudoku digits and vertices in a Kochen–Specker graph give candidate value and row symmetries. Start with value precedence on a sudoku toy, then count pruning on an input whose clues preserve the proposed permutation. A learned clause moved by a permutation needs the symmetry and any associated proof assumptions checked. |
| `d96.58` | A larger local-search share found checked models on `hgen` seed instance `170058440` and `Folkman-190` at one search seed. Repeat at three seeds on those and small colouring controls where the reader found no global constraint. Compare models found at equal work. The default finds models of both now (`170058440` in 1,329 seconds, the three `Folkman-190` formulas in 814 to 1,596 seconds), so the question is how reliably it does. |
| `d96.63` | Fixed-depth splitting left almost all the work in one subproblem on argumentation and gave no answered subproblem on the tested van der Waerden formula. Try an adaptive lookahead split on those cases. A cube is a set of temporary decisions. Include cube generation in the work budget and check how evenly the cubes divide the work. |
| `d96.66` | Transitivity and fill-in together account for about 98% of the large hypertree-width CNF. Count each class separately and inspect an accepted proof from a smaller sibling before trying to generate transitivity clauses on demand. |
| `d96.68` | Dropping ordering clauses helped some 51-ball weighing-puzzle toys. Identify exactly which clauses express the ordering and check a reordered assignment against the full CNF. Compare with the existing weighing-puzzle pass before testing larger cases. |
| `d96.73` | For Hamiltonian cycle CNFs with binary positions, check whether a propagator that rules out a proper subtour adds facts beyond the existing clauses. Verify the correspondence to the input positions and check proof clauses on a case with a small subtour. |

The survey also proposed handing the reader's certified at-most-one constraints directly to matching and counting. The shipped demand check already uses them. Test the first two consumers without solver changes by appending the certified exclusions on a chessboard or pigeonhole control alongside `d96.90`.

## Open software, circuit and arithmetic verification experiments

| Bead | Evidence and next check |
|---|---|
| `d96.50` | Initial variable elimination, which resolves away variables before search, refuted nine CBMC hash-table implementation benchmarks in 211 to 388 seconds at seed 0. Four had timed out in both earlier defaults. Repeat at three seeds with `--fastel=1` and check proofs against the original formulas. The smaller size-10 proof passed. A setting for more benchmark families needs a separate paired work-budget comparison. |
| `d96.53` | For the `Nb44T6` and `Nb54T6` tensor-decomposition benchmarks, clausal proofs on small equation subsets passed. Independently verify that each core is a clause subset of its original input before trying `Nb51T6` and `Nb52T6`. A reader for these decomposition benchmarks needs a checked mapping from the recovered equations to the source clauses. |
| `d96.59` | Starting enumeration immediately on the synthetic random table circuit found a checked model in 63 seconds. The default search took 633 seconds. Test `--structenumdelay=0` on a few circuits of the same generator and report the budget spent before ordinary search. The default solves every circuit of that generator on the three tracks, so this can only save time. |
| `d96.60` | The boundary-state calculation on `bvsub_19952` reports no reachable terminal state. Check the relation between adjacent slices and the initial and final constraints. Export a clausal proof of the boundary invariant before claiming a refutation. |
| `d96.67` | The tested exponent and mantissa splits for `grs` floating-point adder equivalence cost more in total than the plain run. Fix one case and measure whether merging equivalent gates within it makes a net difference. For `eqspct`, `mulhs016` and `gm16`, first diagnose which circuit definitions the reader misses. These miters ask if two multiplier implementations can differ on the same input. |
| `d96.69` | On the `oisc` and `subrv` verification cases, a few open cases account for most control-split work. Compare solving those cases in the same solver under assumptions, reusing valid learned clauses, with the existing separate searches. Include proof checking in the comparison. Related open proof tasks are `d96.8.8` and `d96.8.9`. The default refutes all eight `oisc` formulas of the three tracks, and the checker finishes none of their proofs, so the proof tasks come first. |
| `d96.70` | AMSAT is faster on several arithmetic and hardware verification CNFs. Measure the existing probing controls on `trig`, `test_v7_r17` and `bmc_QICE_snp_vld_30` before adding failed-literal probing under shallow decisions. A failed literal is a literal that leads to conflict when assumed. |
| `d96.71` | Planning and reconfiguration CNFs repeat a transition relation by time step. First check a state invariant, a property true initially and preserved by each transition, or a bound over the changed variables in one transition. The earlier work copying learned clauses across frames is closed. |

Earlier open work on graph encodings (`d96.6`) and weighted decision diagrams (`d96.16`) supplies the comparison methods for the graph and machine experiments above. A decision diagram represents a constraint as choices on variables leading to acceptance or rejection.

Use the earlier unsuccessful runs as controls. Adding support clauses to the `rbsat`, `connm` and subgraph-isomorphism CNFs produced no answer at 900 seconds. The published variable-addition preprocessor produced no answer on the tested `rbsat` or `reg-n` rewrites with this solver. The station reduction relies on a checked model extension, and the shipped block reader uses complete clause blocks. Repeating either earlier transformation would need a different hypothesis about the clauses it exposes.

## Recommended order

1. Reproduce the proof-output failure in `d96.98` and finish the active proof and release checks. A failed proof write affects what reasoning the solver can certify even on a small input.
2. Check the one-break contradiction in `d96.76`. This closes a specific gap between the verified fixture implications and a proof for the complete input. A successful proof makes the tight-budget experiment `d96.77` the next sports-scheduling test.
3. Run two small comparisons using existing code. Repeat the station reduction on `58-134003` with the verified model replay, and repeat initial elimination on the CBMC hash-table implementation benchmarks with proofs. The station result has one reduced run. The elimination result has one seed per input.
4. Check the missing vertex in `d96.94`, the tight Hall proof in `d96.52`, and the context reader in `d96.102`. Each has a concrete input and a result that can be checked before changing the search. Test `d96.80` on the tables in the meantime. Leave the larger engines, extra symmetry and higher search budgets behind their first checks in the tables above.

Use a named benchmark roster and matched work budgets for comparisons. Record checked answers, checker timeouts and solver timeouts separately. For a transformation, check any new clauses or variables and verify a returned model against the original CNF. Check one control on which the transformation should have no effect. The follow-up supplies clause checks and witnesses, and the timing leads still need repetitions.
