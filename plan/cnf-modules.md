# Can small parts of a CNF be solved separately?

Would computing a circuit cone once save search? Could we instead hide it
and restore only the constraints needed to decide the formula? Both methods
need to know which variables the rest of the formula can see.

**Recommendation.** Test short implied clauses from small blocks during
ordinary search. Keep the original clauses. Defer a separate search mode
that waits for an entire candidate model. On three hard formulas, unit
propagation through the original clauses alone rejected every candidate in
the replay. The opportunities for earlier propagation varied widely.

**Follow-up.** The [measurement during ordinary search](cnf-module-trails.md)
found that many missed literals stayed open across hundreds of decisions.
On the bit-vector circuit binary clauses already proved over 600 missed
units at each of two seeds. Test the timing of binary probing first.

## One example for both questions

Let the inputs be `x,y`, the private variables `h,k`, and the outputs
`z,w`. Write `h = x XOR y`, `k = h XOR y`, `z = k`, `w = h XOR x`.
Each XOR takes four clauses, and the equality takes two. The rest of the
formula may mention any of `x,y,z,w`.

| x | y | h | k | z | w |
|--:|--:|--:|--:|--:|--:|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 0 | 1 | 1 | 0 | 0 | 1 |
| 1 | 0 | 1 | 1 | 1 | 0 |
| 1 | 1 | 0 | 1 | 1 | 1 |

1. **Exact projection** keeps precisely the boundary assignments that extend
   to the private variables. Reading across the table gives `z = x` and
   `w = y`. Four binary clauses replace 14. With `x = 1`, unit propagation
   on the 14 clauses leaves `z` open. The new clause `¬x ∨ z` forces it.
2. **Abstraction** can start with the 14 clauses removed. Suppose the
   outside requires `x ≠ z`, encoded by `(x ∨ z) ∧ (¬x ∨ ¬z)`. A candidate
   with `x = 1, z = 0` has no row. The two assumptions alone already fail,
   independent of `y,w`. Refinement adds `¬x ∨ z`, which excludes four
   boundary assignments. The opposite mismatch gives `x ∨ ¬z`. Together
   they refute the outside. No clause about `w` was needed.
3. **Certification.** Assuming the first mismatch alone leaves two
   incompatible XORs with no unit clause. Splitting on `y` gives a conflict
   by propagation in each branch. Derive `¬x ∨ z ∨ y` and `¬x ∨ z ∨ ¬y`,
   then resolve on `y`. The reverse direction works the same way. A DRAT
   proof, a checkable sequence of clause additions and deletions, passed
   drat-trim on this example.

## Which variables can be hidden?

A cone of influence contains the logic that can affect an output. A
fanout-free cone has no internal signal used outside it. A shared signal
must remain visible or all uses must be included. For several outputs we
keep their **joint** relation. For example, if a private free bit `p`
feeds `u = p XOR a` and `v = p XOR b`, either output alone can take either
value. Together they require `u XOR v = a XOR b`.

No circuit direction is needed. Write the formula as
`E(B,Y) ∧ M(B,H)`, where `H` occurs only in the chosen clauses `M`.
The exact replacement is `R(B) = ∃H M(B,H)`. The outside `E` can assign
shared inputs, outputs or both. To accept SAT, recover a witness for each
private set and check every original clause. Blocks can share boundary
variables. They cannot independently choose the value of a shared variable.

A weaker summary `A` must satisfy `R ⇒ A`. UNSAT of `E ∧ A` establishes
UNSAT of the original, provided the summary and refutation are certified.
SAT only supplies a candidate. Check each block under the proposed
boundary values. A failed core is a subset of those assumptions already
inconsistent with the block. Negate it into one clause or restore the
offending block. On a budget limit there is no deduction. For a larger
block this check could use one solver repeatedly under assumptions.

## What the literature and solver 13 already cover

- **Circuit cuts and CNF.** A cut is a set of signals intercepting all
  input paths to an output. [Eén, Mishchenko and Sörensson](https://people.eecs.berkeley.edu/~alanmi/publications/2007/sat07_map.pdf)
  use small cuts to choose a circuit encoding. [Eén and Biere](https://cca.informatik.uni-freiburg.de/papers/EenBiere-SAT05.pdf)
  eliminate variables by resolution while limiting clause growth. In solver
  13, bounded variable elimination already does that. Gate extraction and
  [clausal congruence closure](https://cca.informatik.uni-freiburg.de/papers/BiereFazekasFleuryFroleyks-SAT24-preprint.pdf)
  merge equivalent gates. [Clausal equivalence sweeping](https://cca.informatik.uni-freiburg.de/papers/BiereFazekasFleuryFroleyks-FMCAD24.pdf)
  uses small SAT calls to find constants and equivalent literals. A joint
  relation can also imply clauses involving three or more signals.
- **Binary decision diagrams (BDDs)** share identical subfunctions in a
  graph of variable tests. [SBSAT](https://www.jucs.org/jucs_10_12/function_complete_lookahead_in.html)
  combines BDD reasoning with search. [Bryant and Heule](https://www.cs.cmu.edu/~bryant/pubdir/tacas21.pdf)
  show how to certify BDD operations including existential quantification.
  Variable order and intermediate sizes matter. Solver 13 recognizes
  specific counters encoded as diagrams and enumerates inputs of small
  circuits to find models. Neither operation computes general local
  projections. The earlier global equivalence search proved about 49,000
  equalities on the hypotenuse circuit and still timed out. The number
  of true consequences alone is a poor reason to add them.
- **Recovering modules.** [Hierarchical community structure](https://www.cs.toronto.edu/~noahfleming/papers/HCS.pdf)
  describes nested clusters in the graph of variables that occur together.
  A cluster with many internal edges may still expose hundreds of variables.
  Count distinct boundary variables before attempting a table. [Component
  caching](https://www.cs.toronto.edu/~fbacchus/csc2512/Readings/Pipatsrisawat-Darwiche2007_Chapter_ALightweightComponentCachingSc.pdf)
  reuses results when assignments disconnect the residual formula. That
  can expose separations absent from the input.
- **The debugging papers distinguish two directions.**
  [Safarpour and Veneris](https://www.eecg.utoronto.ca/~veneris/TCAD09.pdf)
  use state abstraction on flat designs and function abstraction with a
  design hierarchy. [Keng and Veneris, 2011](https://www.eecg.utoronto.ca/~veneris/aspdac11.pdf)
  restrict behavior using simulation and use UNSAT cores to relax selected
  modules and time frames. In general CNF, fixing a jointly realizable
  boundary tuple can restrict the search for a model. Failure under that
  restriction does not refute the original. With no known trace, arbitrary
  output values need an extension check.
- **The closest match** is [Keng and Veneris, 2012](https://www.eecg.utoronto.ca/~veneris/12dac.pdf).
  They retain clauses involved in conflicts in later windows, validate proposed
  solutions on the concrete windows, and put back clauses from failed
  checks. Their [2009 interpolation paper](https://www.eecg.utoronto.ca/~veneris/fmcad09.pdf)
  gives another way to retain constraints. An interpolant for inconsistent
  parts is a formula on their shared variables implied by one part and
  inconsistent with the other. A failed-core clause is such a separator
  for one rejected assignment. A full interpolant can exclude many more.
- **General SAT.** [Hamadi, Marques-Silva and Wintersteiger](https://arxiv.org/abs/1111.0371)
  reconcile partitions using interpolants. [Bayless et al.](https://www.cs.ubc.ca/labs/isd/projects/modularsat/papers/modsat_ic3.pdf)
  also propagate between modules during partial assignments.
  [Speculative SAT Modulo SAT](https://link.springer.com/chapter/10.1007/978-3-031-57246-3_4)
  interleaves decisions and passes learned clauses in both directions.
  Strict partitions can make proofs longer when good intermediate clauses
  mix private variables from different parts. These are precedents for the
  mechanism. Their benchmarks do not establish a gain on our CNFs.
- **Parity is a separate issue.** A chain of XOR gates has a linear-size
  CNF with auxiliary variables. Eliminating them all from an `n`-variable
  parity relation requires `2^(n−1)` clauses over the original variables,
  since each forbidden assignment needs its own clause. Even with a short
  input, some [Tseitin contradictions on bounded-degree expander graphs](https://www.cs.toronto.edu/~noahfleming/papers/Alasdair.pdf)
  require exponentially long resolution proofs. Adding equations modulo
  two by Gaussian elimination handles their parity directly. Keep that
  reasoning where it applies. A different search order alone cannot remove
  a lower bound on resolution.

## What the small experiment measured

1. From the 2025 training split, take formulas unanswered by the default
   in the December 14 comparison at seed 0 and 1,800 seconds. Limit the
   input to 1.3 million clauses. Take the smallest by clause count per
   family, keeping both unrelated singletons. This gives 14 deliberately
   selected formulas. No validation or 2026 holdout formulas were used.
2. Propagate root units. Start with low-degree variables, where degree is
   the number of other variables sharing a clause. Add a neighbor that
   leaves the fewest visible variables, breaking ties by variable number.
   Collect every clause touching the two to eight private variables.
   Protect the boundary from later elimination. The blocks have disjoint
   clauses. Limit the boundary to six or eight at **every** step. The
   search can miss a large block whose boundary becomes small only later.
3. Evaluate the clauses together as a truth table, eliminate the private
   variables and verify the resulting CNF against the projected table.
   A prime implicate is an implied clause from which no literal can be
   removed. Greedily take the prime implicate that excludes the most
   uncovered forbidden rows, preferring shorter clauses on ties. This
   cover is exact, though it can be larger than the minimum.
4. For up to 128 uniformly sampled nontrivial blocks per formula, test
   prime implicates against propagation on the **whole original CNF**.
   Falsify the whole clause to test a conflict. Falsify all but one
   literal to test whether propagation forces the last one or conflicts.
   Count a block once per type of miss. These are possible assignments,
   with no estimate of how often the solver encounters them. A compact
   exact cover need not propagate all the consequences of the full table.

With an eight-variable boundary the search found 94,000 blocks on seven
formulas. Of these, 14,959 had some choice of inputs for which every
input pattern gave exactly one tuple of two or more outputs. This test
also counts constant outputs. It establishes a function in some direction,
without identifying the designer's intended direction.

| Formula | Blocks | Multiple outputs | Clauses saved if smaller | Missed forced literal | Missed conflict |
|---|---:|---:|---:|---:|---:|
| Circuit multiplier | 21 | 1 | 144 (0.67%) | 21/21 | 15/21 |
| Factoring | 2,007 | 1,796 | 1,897 (2.73%) | 126/128 | 12/128 |
| Split multiplier | 2,873 | 3 | 38,639 (12.53%) | 124/128 | 0/128 |
| Pyramid | 508 | 79 | 1,848 (0.38%) | 45/128 | 23/128 |
| School timetable | 31,442 | 0 | 61,157 (7.48%) | 2/128 | 0/128 |
| Hypotenuse circuit | 19,216 | 7,516 | 45,328 (5.12%) | 97/128 | 26/128 |
| Bit-vector circuit | 37,933 | 5,564 | 93,151 (7.47%) | 121/128 | 20/128 |
| Other seven combined | 0 | 0 | 0 | — | — |

Percentages use each formula's clause count after root propagation.
The other seven were case6, lockchart, connm, argumentation, frb, rbsat
and TT7F. The 536/789 forced-literal misses give roughly equal weight
to each sampled formula, except the small multiplier. The sample does
not estimate a rate across all 94,000 blocks.

| Boundary limit | Blocks | Replacing all blocks | Replacing only smaller ones |
|---|---:|---:|---:|
| 6 | 47,753 | 49,957 fewer clauses | 122,735 fewer (2.66%) |
| 8 | 94,000 | 99,835 more clauses | 242,164 fewer (5.25%) |

The denominator is 4,615,171 clauses. At width eight, an exact projected
table fits in 256 bits. Reduced ordered BDDs for the same relations used
2,058,521 nonterminal nodes in total, testing larger variable numbers
first with sharing only inside each diagram. These are final sizes. We
did not time a BDD implementation or measure larger boundaries. For
this width a 32-byte table is the simpler starting point.

**What remains after simplification?** We repeated the block search on
the clauses reconstructed from the proof log near 1,000 conflicts for
the three smallest inputs with blocks. These are newly selected blocks.
The split multiplier still offered 33,931 fewer clauses out of 307,342,
with a missing propagation in 124/128 samples. Factoring fell from 2,007
blocks to 170, with 835 clauses saved and 118/128 misses. The circuit
multiplier gave 13 blocks, 131 clauses saved and 12/13 misses. The
reconstruction matched the solver's binary and longer clause counts
except for 12 extra binary clauses on factoring. This checks clausal
propagation only. Other reasoning in the solver may already infer more.

## Can refinement do less work?

On the same three small inputs we ran solver 13 at seeds 0 and 1, up
to 2,000 conflicts per call and five calls per method. Every call began
from the root-simplified input or a transformation of it. A new process
loaded the current clauses, so only explicit refinements carried over.
We checked every outer model. A model must pass all blocks, be extended
to their private variables and satisfy the original CNF before it counts.

1. Run the full formula and the version with only smaller exact replacements.
2. Hide every width-eight block. For each failing block add one shortest
   implied clause falsified by the proposed tuple. Repeat with every
   implied unit and binary clause of each block present from the start.
3. Try restoring every failing block in full instead of adding one clause.
4. Replay the first clause-at-a-time method at seed 0. Leave any variable
   absent from the current outside formula open. Check each block against
   its remaining assigned variables. Separately, apply the outside
   assignment to the original CNF and run unit propagation.

No method decided an original formula within these limits. Across the two
seeds, 62 of 82 calls gave spurious candidates and 20 hit the conflict
limit. Both seeds gave the same rejection counts. Many candidates came
before any conflict, so the seeds give little independent evidence.

| Formula | First five rounds, failing blocks per candidate | Distinct failed blocks | With units and binaries initially | Restoring full blocks |
|---|---|---:|---|---|
| Circuit multiplier | 18, limit | 18/21 | limit | 18, limit |
| Factoring | 322, 20, 1,020, 213, 178 | 1,201/2,007 | 20, 854, 346, 146, 176 | 322, 974, 390, 47, limit |
| Split multiplier | 1, 1, 1, 1, 4 | 8/2,873 | 1, 1, 1, 1, 4 | 1, 1, 1, 1, 4 |

The distinct count spans the first method only. A limit means no further
candidate in that call. On factoring, restoring whole blocks had already
put back 1,733 of 2,007 by the fifth call. On the split multiplier, a
different block rejected the candidate in each of the first four rounds.
The small number of failures makes this the best case for trying an
incremental solver that retains learned clauses, if we revisit refinement.

**The check on missing variables mattered.** On the first factoring
candidate 663 of 7,497 boundary variables had disappeared from the
outside. Only 42 of 322 individual rejections were unavoidable with those
bits open. On round two of the split multiplier, each block separately
admitted some completion with the absent bits open. Unit propagation
across the original clauses still found a conflict. Neighboring blocks
share bits and cannot choose their completions independently.

**All 11 replayed candidates failed by unit propagation** with absent
variables left open. This is the main objection to waiting for a complete
model. These runs do not establish a speed ratio. The diagnostic pays for
repeated preprocessing, precomputes the small relations, and gives the
methods different total budgets. The solver's work counter excludes the
Python analysis. Even the smaller exact version reaching 2,000 conflicts
in less work says nothing about how many conflicts a solution will need.

## Decision

1. **Measure earlier propagation first.** Keep the original clauses.
   On actual partial assignments where unit propagation has stopped,
   ask whether a block would force an extra literal or detect a conflict.
   Start with the split multiplier. Use the school timetable as a check
   against treating clause reduction as a proxy for better propagation.
   For each useful consequence record the clause length, reuse, work and
   proof cost. Prefer short clauses with a cheap derivation. Stop if they
   rarely apply or disappear during simplification.
2. **Defer a separate abstraction mode.** If larger modules with sparse
   failures turn up, check them under partial assignments and reuse the
   solver between calls. A restricted trial could run at a restart, when
   the solver returns to the root. Keep focused and stable search available
   on the full formula. Return only clauses proved from the original CNF.
   Proving a clause under temporary restrictions requires including those
   assumptions in the reason. A proof valid only after dropping clauses
   needs checking before it is used with the full formula.
3. **Require a measured gain.** If the first check succeeds, compare the
   default, detection alone, and detection plus clauses at matched work
   budgets on fresh seeds. Include the cost of constructing and checking
   the clauses. The current evidence supports a measurement only.

## Reproduction

The input list comes from [the training split](../benchmarks/rl/structure_2025.tsv)
and [the default run](../benchmarks/rl/readers_2026-12-14.tsv). The
[scan](../benchmarks/rl/module_measure_2026-12-16.tsv), [post-simplification scan](../benchmarks/rl/module_held_2026-12-16.tsv),
[refinement rounds](../benchmarks/rl/module_refine_2026-12-16.tsv)
and [candidate replay](../benchmarks/rl/module_audit_2026-12-16.tsv)
give the full names, sizes and outcomes. In the scan, `saved` sums only
positive reductions. `replacement` counts the clauses from replacing all
blocks. In the replay, `definite` counts individual blocks still impossible
with absent variables open. `propagation_conflict` tests the entire input.

Run at the repository root with the 2025 inputs, the release solver and
drat-trim installed. The machine used one Xeon Gold 6154 core, Python
3.12.3 and a 16,000 MiB address-space limit. The four measurements took
about 403 CPU seconds combined. The largest used about 1.1 GiB of resident
memory. The 2026 holdout was untouched. No solver or default changed.

```sh
ulimit -v 16384000
taskset -c 35 python3 tools/module_census.py selftest
taskset -c 35 python3 tools/module_probe.py selftest
taskset -c 35 python3 tools/module_census.py measure
taskset -c 35 python3 tools/module_probe.py held
taskset -c 35 python3 tools/module_probe.py refine
taskset -c 35 python3 tools/module_probe.py audit
```

December 16, 2026. Local logs in `log/cnf-modules-2026-12-16/`.
Solver SHA-256 `e9f6ed87ae1a365b81549f9444a959fd30141bfa5b2a79c58c1124e404d30e5c`.
Beads `SAT-playground-d96.34` and `SAT-playground-d96.35`.
