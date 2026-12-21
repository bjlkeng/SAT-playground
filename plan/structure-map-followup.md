# Structure in hard scheduling, exact-cover and list-colouring CNFs

December 21, 2026

Which constraints in the hard CNFs can support a stronger refutation or a more direct route to a
model? This follows up the structure map on five non-cryptographic groups. It uses the same hard set
and distinguishes a clause check, a structural argument and a solver measurement. Cryptographic
instances are outside the scope of this report. [Original structure map](structure-map.md)

## Result

The strongest new refutation candidate is a lower bound on home and away breaks in sports
scheduling. Each half of the schedule requires enough breaks that three formulas exceed their
budget by exactly one. A direct construction also gives checked models for two social-golfer
formulas that both default runs timed out on. For station repacking, the saved model of the reduced
formula extends to a model of the original. The exact-cover formulas have four-row blocks that
give two alternatives per block. The cheap machine-scheduling bounds give no refutation.

| Recovered constraint | Hard formulas | Timed out twice | What the check established |
|---|---:|---:|---|
| Fixtures in two halves and a break budget | 6 | 5 | The original clauses give a contradictory lower and upper bound on three formulas |
| Weekly partitions with a budget of unused player pairs | 11 | 11 | Checked the seven table encodings and constructed models for two |
| Four-row blocks of exact cover | 3 | 1 | All three have 120 blocks and 600 options. Two implied clauses complete the one weakened block |
| Job assignments and per-machine capacities | 10 | 9 | Load and duration-class bounds refute none |
| Station domains and forbidden channel pairs | 1 | 0 | The extended assignment satisfies all 799,432 original clauses |
| **Total** | **31** | **26** | |

“Timed out twice” means at 1,800 seconds in both default runs of December 16. The other five
formulas took at least 600 seconds in one run and were solved in both. These are historical
classifications. The two golfer models and three scheduling contradictions do not change the
default solver's measured result. [Hard-set table](../benchmarks/rl/structmap_2026-12-20.tsv)

## What was done

1. Selected the five groups from the 2023–2025 hard set. Used the slow siblings as controls when
   the set had them.
2. Checked the four-row blocks and the six sports-scheduling encodings against their original
   clauses. Checked the constraints in the seven table encodings, constructed two schedules and
   verified both assignments. Used the prior reading for the four context encodings.
3. Checked the interference bound for each of the 600 station removals. Reversed the removal
   order on the saved assignment and checked the extended model with the repository's assignment
   checker.
4. Rechecked the previously recovered capacities against all 279 original machine diagrams, then
   computed integer load and duration-class bounds. Each CNF check used one pinned core. There
   were no new solver benchmarks.

## 1. Home and away breaks in two halves

A break is two consecutive home games or two consecutive away games for the same team. The CNFs
give each pair of teams an at-least-one fixture clause in **each half** of the season. Each candidate
fixture implies opposite venues for its two teams. In a half with zero breaks, a team must alternate
home and away, so its first venue fixes the rest of that half. Two such teams with the same first
venue can never meet in that half. At most one team can start home and have no break, and at most
one can start away and have no break. With `n` teams, at least `n − 2` teams must therefore have a
break within each half. Those breaks are on distinct team and round pairs, so the lower bound is
`2(n − 2)`. This closes the gap between the previous map's full-season argument and the bound used
in the benchmark descriptions. [Earlier scheduling reading](../log/structmap-2026-12-20/group-A.md#1b-break-scheduling-break_-6-three-without-a-model-all-unsolved-three-with)

**A four-team example.** Let `hₐ₁` mean team `a` is at home in round 1. Let `bₐ₁` mean it breaks
between rounds 1 and 2, and let `mₐᵦᵣ` mean `a` hosts `b` in round `r`. The
clauses `(bₐ₁ ∨ hₐ₁ ∨ hₐ₂)` and `(bₐ₁ ∨ ¬hₐ₁ ∨ ¬hₐ₂)` force alternation when `¬bₐ₁` holds. A
fixture literal `mₐᵦᵣ` implies `hₐᵣ` and `¬hᵦᵣ`.

| Step | Consequence |
|---|---|
| Set both teams' internal break literals false and start both at home | Both have the venue sequence home, away, home |
| Propagate the fixture clauses | Every fixture literal between them in those three rounds becomes false. Their at-least-one fixture clause conflicts |
| Repeat for a start away | Each first venue supports at most one team without a break. At least two teams break in each half |
| Add the two halves | Four breaks are necessary. A budget of three gives a contradiction |

The check found all 3,588 venue conflicts used by this argument in the six original CNFs. Each
is a RUP check, meaning that assuming the premises produces a conflict by unit propagation. It
also checked the upper bound directly. For each counter merge it considered all possible input
counts, capped at one above the budget, and checked which output literals the implication clauses
force. It combined counts only across disjoint sets of break variables. At the root, a unit clause
sets the output false even though any assignment over budget forces it true. This is a checked
structural argument. Exporting a proof in the repository's proof format remains open.

| Formula | Teams | Lower bound | Upper bound from the counter | Result of the bound |
|---|---:|---:|---:|---|
| `Break_unsat_14_23` | 14 | 24 | 23 | Contradiction |
| `Break_unsat_16_27` | 16 | 28 | 27 | Contradiction |
| `Break_unsat_18_31` | 18 | 32 | 31 | Contradiction |
| `Break_18_32` | 18 | 32 | 32 | Budget is tight |
| `Break_triple_20_36` | 20 | 36 | 36 | Budget is tight |
| `Break_20_72` | 20 | 36 | 72 | The bound leaves 36 breaks available |

1. **Missing refutation pass.** Recover the fixture clauses, the alternating-venue implications
   and the counter. Derive clauses for the two possible starting venues and add the resulting
   cardinality inequalities. First produce a checked proof of the one-break contradiction for the
   14-team instance. The 18-team instance with budget 32 is a boundary control.
2. **Propagate when the budget is tight.** In each half, exactly two teams then have zero breaks,
   one for each starting venue, and every other team has exactly one. The transition between the
   halves cannot have a break. Derive these consequences and check how many fixture literals they
   force before making any search change.
3. **Use the mandatory fixtures of a shorter interval.** If three teams must all play one another
   in a given interval, one of them must break there. An odd cycle in the mandatory-fixture graph
   gives the same lower bound because zero-break teams on a cycle would need alternating first
   venues. Use disjoint intervals or a justified sum over their break literals to avoid counting
   the same break twice. This gives a test for schedules whose encoding has no complete half.

## 2. Weekly partitions and unused pairs

In social golfer, each week's groups partition the players, and a player pair may meet at most
once. The seven table CNFs have exactly-one clauses for each slot and at-least-one clauses for
each player and week. There are as many slots as players, so each player takes exactly one slot.
The original clauses define group membership and make a pair's meeting in a group imply its
meeting literal for the week. The week literals for each pair have pairwise exclusions.

In a schedule with `N` players, `p` players per group and `W` weeks, each player has exactly
`W(p − 1)` distinct partners. The graph of unused pairs must have degree `N − 1 − W(p − 1)` at each
player. This is a perfect matching when the degree is one. That happens in the two 18-player,
eight-week table formulas and in the 32-player, ten-week context formula. The clause check here
covers the table reading. Applying the degree constraint to the context CNF requires checking how
it enforces the corresponding membership and meeting rules. [Earlier golfer reading](../log/structmap-2026-12-20/group-B1.md#2-social-golfer-11-formulas-all-unsolved)

**A four-player example.** After week 1 uses pairs `ab` and `cd`, and week 2 uses `ac` and `bd`,
only `ad` and `bc` remain. Each player has one unused partner. If the search has ruled out `ad`
in every week, it has fixed `ad` as unused. Then every other pair incident on `a` or `d` must
meet. A second forced-unused pair incident on either player gives a conflict.

| Groups × players × weeks | Hard CNFs | Unused partners per player | Evidence here |
|---|---:|---:|---|
| 6 × 3 × 8 | 2 | 1 | Table clauses checked |
| 6 × 4 × 6 | 3 | 5 | Two table readings checked. One context reading from the earlier map |
| 6 × 5 × 6 | 1 | 5 | Table clauses checked |
| 8 × 4 × 8 | 3 | 7 | Two checked models for the table encodings. One context reading from the earlier map |
| 8 × 4 × 9 | 1 | 4 | Context reading from the earlier map |
| 8 × 4 × 10 | 1 | 1 | Context reading from the earlier map |

1. **Construct schedules on recovered player and group variables.** For the eight-week example,
   use four classes of eight players and take one from each class per group. Shift the eight
   indices within each class across the weeks so that the relative shift of each pair of classes
   takes all eight values. Each cross-class pair meets exactly once, giving 384 distinct meetings.
   Relabel the players to agree with the 32 fixed slots in the symmetry-breaking variant. The
   verifier accepted all 190,528 and 190,560 original clauses respectively. This supplies models
   for two encodings of one design.
2. **Propagate the unused-pair degree.** When the degree is one, eliminating all ways for a pair
   to meet fixes an edge in the unused-pair matching. A player with no eligible unused partner,
   or a residual graph with no perfect matching, gives a conflict under the current decisions.
   Check on the 18-player tables how often this forces a fact before ordinary unit propagation.
   This checks the matching on unused pairs. The existing pass matches positive clauses to
   distinct at-most-one constraints.
3. **Preserve weekly partitions during local search.** Swap two players between groups in one
   week and score repeated pairs and players that are short of viable unused partners. A swap
   preserves group sizes and all slots. Measure on the same table CNF with the same assignment
   checker. The earlier map proposed swaps. The remaining-pair degree gives a separate quantity
   to measure during those runs.

## 3. Four-row exact-cover blocks

An exact cover chooses options so that every row contains exactly one chosen option. The three
formulas listed as `knights-tour` in the hard-set table all have the same incidence structure.
In each block, four rows form a cycle. Each option in the block covers the two rows at the ends
of one side of this cycle. A cover of the four rows therefore uses one option on each of two
opposite sides. Each option belongs to two distinct blocks. The check recovered 120 blocks and
600 options in each formula. The other two files have 480 explicit exactly-one constraints.
In `case6`, 479 are explicit. The checker recovered the two missing pair exclusions by unit
propagation from the same block, then checked that the completed cover implies every original
clause. Detection used the input order to propose blocks and checked the full incidence of each
block. [Earlier exact-cover reading](../log/structmap-2026-12-20/group-B1.md#6-hamiltonian-cycles-and-exact-cover-7-formulas-2-unsolved-4-slow-1-solved-in-one-run)

**A four-row example.** Take rows `(a ∨ d)`, `(a ∨ b)`, `(b ∨ c)`, `(c ∨ d)` in that order. Suppose
only the first row lacks the clause `(¬a ∨ ¬d)`. Set `a` and `d` true. The second row forces `¬b`
and the fourth forces `¬c`. The third row conflicts. This supplies the missing exclusion. The
block now chooses either `a,c` or `b,d`. Real sides can have several candidate options, and each
chosen option also covers a side in a second block.

1. **Recover the block before deducing exclusions.** A four-cycle whose other three rows are
   exactly-one can supply the missing exclusions in the fourth. Verify each added clause by unit
   propagation. On `case6` the full exact-cover constraints then give an equivalent formula.
2. **Choose a block's opposite sides, then use matching.** With the two active sides selected in
   each block, make a vertex for each active side and an edge for each option joining two of
   them. A perfect matching of this graph covers every active side exactly once. For a fixed
   selection this gives a model or rules out that selection. Compare with choosing one option
   at a time. The earlier run of Algorithm X, backtracking over individual exact-cover options,
   found no cover in 290 seconds on two of the files.
3. **Propagate loss of a side under partial choices.** If every option of a side would require an
   inactive side elsewhere, the block must choose its other pair of opposite sides. A block that
   loses both pairs gives a conflict. First check this implication on prefixes of choices from
   known models and compare it with unit propagation over the original clauses.

## 4. Machine loads and eligible jobs

Each job must go to one eligible machine. Each machine bounds the sum of the durations of its
assigned jobs. A decision diagram represents that constraint as a sequence of tests on job
variables, ending in acceptance or rejection. The existing reader recovers durations and room
from those diagrams. Prior runs found that adding implied pair exclusions closes much of the
unit-propagation gap and yielded two additional late solves on one formula over 45 runs. This
follow-up tested whether independent capacity bounds identify a shortage at the root.
[Existing reader and experiments](../solver/13-kissat-rs/README.md#weighted-sums-written-as-decision-diagrams-the-first-step-2026-11-3012-01-bead-sat-playground-d9616)

**A two-machine example.** Let three jobs of duration five each choose one of two machines, each
of capacity eight. The clauses `(xᵢ₁ ∨ xᵢ₂)` require a placement for each job. The total duration
15 fits under the nominal capacity 16. A machine can fit only one of the eligible five-unit jobs,
so there are two slots for three jobs. The same conflict follows by computing each machine's largest
reachable load as five and adding those loads to get ten.

| Bound tested on 10 formulas | Result |
|---|---|
| Add nominal rooms and compare with total required duration | No shortage |
| For each machine, add only the largest load reachable from eligible jobs | Reduced nominal room on six formulas. No shortage |
| Compare the largest reachable loads of each machine prefix with the jobs confined to it | No shortage |
| For each duration threshold, count how many jobs at least that large each machine could take | No shortage |

For example, the timed-out 19-machine formula with 36 jobs has 1,374 units of total reachable load
for 1,353 units of required duration. It passes these checks. The timed-out 12-machine formula has
only six units of slack on the recovered durations. This is the difference between the sum of its
machines' capacities and its jobs' required durations. These separate bounds let several machines
use the same jobs when estimating their capacity. They leave open whether a single schedule can
pack all the jobs simultaneously.

1. **Propagate a necessary load interval.** Subtract the other machines' largest reachable
   additional loads from the total duration of the remaining jobs. Machine `i` must absorb at
   least the difference. With six units of slack, no machine can fall more than six
   below its individual reachable maximum. Check whether this interval forces placements after
   a few decisions. Recompute the intervals after changing an eligible job set.
2. **Combine feasible machine assignments.** Keep the sets of jobs that meet each machine's load
   interval, then ask whether one set per machine covers every job exactly once. Testing a linear
   relaxation, which allows fractional choices of these sets, still gives a necessary condition.
   The job equalities couple the machines. A refutation needs a certificate of the contradiction
   and a check that no omitted machine set invalidates the bound. Start on the 19-machine formula
   as a check against the previous constraint-solver result on its recovered problem.
3. **Search over nearly full machines for models.** Choose the machine with the fewest remaining
   feasible job sets after accounting for already assigned jobs. Test this on the tight
   12-machine case against the earlier machine-by-machine search. An assignment to the recovered
   job variables must extend through the generator's pruning clauses. Check every original
   clause before counting a model.

## 5. Station channels and reversible removal

The station formula has an exactly-one channel choice per station and negative pairs for
interference. In the saved reduction, removing a station dropped its domain clause and its
negative pairs. The reduction is useful when the neighbours still present cannot block all of
that station's channels, even at their largest individual contributions. Then any model of the
remaining formula can be extended by replaying the removals in reverse. Channels fixed false at
the root must be excluded from the available choices.
[Earlier station reading](../log/structmap-2026-12-20/group-B2.md#7b-58-134003-station-repacking-slow-897-to-899-s)

**A two-station example.** Start with `(s₁ ∨ s₂ ∨ s₃)` and `(t₁ ∨ t₂)`, with pairwise exclusions
within each domain. Suppose interference adds `(¬s₁ ∨ ¬t₁)` and `(¬s₂ ∨ ¬t₂)`. Remove station `s`
because the chosen channel of `t` can block at most one of its three choices. The reduced model
chooses `t₁`. Replay the removal, try `s₁` and reject it, then choose `s₂`. Check the restored
clauses and the clauses already satisfied by `t₁`.

| Replay on `58-134003` | Count |
|---|---:|
| Stations removed and restored | 600 of 1,455 |
| Minimum number of channels left by the interference bound | 1 |
| Clauses in the reduced CNF | 564,480 |
| Clauses restored | 234,952 |
| Original clauses satisfied | 799,432 of 799,432 |

The saved reduced-formula run took 380 seconds, compared with 898 and 899 seconds rounded in the
two full-formula runs. The conflicting checks in the original map are resolved for this saved
run. The summary log has no `v` assignment lines. The solver output file has a complete assignment
and satisfies all 564,480 reduced clauses. Extending that assignment, then using the independent
assignment checker on the original CNF, succeeds. The time comparison is still from a single
reduction run. [Saved-run verification](../log/structure-map-followup-2026-12-21/verify.log)

1. **Use reversible removal as preprocessing for channel domains.** Accept a removal only when
   every incident clause is accounted for and some channel must remain available after the
   remaining stations choose. Save the station order and check every clause after replay. The
   cheapest timing test is a paired repeat on the archived case.
2. **Tighten the interference bound using overlapping blocked channels.** The sum of the
   neighbours' maxima can count a blocked channel several times. Bound the union directly for
   pairs of neighbours where that overlap is large. Measure additional removable stations and
   the cost of the check on the same graph.
3. **Separate the remaining station components.** The archived reduction leaves five components,
   the largest with 730 stations. Solve components on their own if the remaining clause sets share
   no variable after root propagation. Assemble their assignments before reversing the station
   removals. Record the component with the most work to see whether the split saves search.

## What the evidence supports

The first candidate for a refutation pass is the per-half break bound. Its contradiction survives
checking the fixture and budget clauses in the original formula. The next evidence to obtain is
a proof accepted by the repository's checker, starting at 14 teams and using the tight-budget
formulas as controls. The station result supports a repeated model-checked reduction experiment.
The golfer construction establishes that the two table encodings admit the same schedule after
relabeling. It leaves the context encodings and the effect of unused-pair propagation open. The
exact-cover reading and the machine load intervals are candidates for measured search experiments.
The 2026 holdout was outside this analysis.

The scripts, raw counts and three checked assignments are in the
[local analysis directory](../log/structure-map-followup-2026-12-21/). The relevant logs are
[break venues](../log/structure-map-followup-2026-12-21/venue.log),
[counter verification](../log/structure-map-followup-2026-12-21/budget.log),
[exact cover, golfer and load checks](../log/structure-map-followup-2026-12-21/structure.log),
[diagram checks](../log/structure-map-followup-2026-12-21/weight-check.log),
[station removals](../log/structure-map-followup-2026-12-21/station-removals.log), and
[verified assignments](../log/structure-map-followup-2026-12-21/verify.log).
Beads `SAT-playground-d96.75` for this report, `SAT-playground-d96.76` for proof export and
`SAT-playground-d96.46` for the original map.
