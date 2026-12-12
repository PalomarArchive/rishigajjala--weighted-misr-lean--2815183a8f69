# A (2 + ε)-approximation for maximum weight independent set of rectangles

**Rishikesh Gajjala, Rajiv Raman, Saurabh Ray**

Lean 4 supplement to the manuscript of 12 December 2026.

The three main results are the $(2+\varepsilon)$ approximation for arbitrary nonnegative weights, the tight $\Theta(1+\log^* n)$ bound for guillotine packings, and the $2^{18}$ rounding guarantee for the clique LP. The [proof guide](VERIFICATION.md) relates the manuscript sections to the Lean modules.

## Start with the statements

[Challenge.lean](Challenge.lean) contains the rectangle model, the objectives for Theorems 1 and 3, and the definition of the enumeration guarantee. It imports only Mathlib. [GuillotineStatement.lean](GuillotineStatement.lean) contains the geometric definitions and Theorem 2. Its only project import is `Challenge`. Neither file contains a proof of a result from the paper.

[Check.lean](Check.lean) applies these specifications to the actual functions defined in the development and prints the axioms of the resulting theorems. [Solution.lean](Solution.lean) is the root of the proof.

| Paper | Specification | Lean theorem to check |
| --- | --- | --- |
| Theorem 1, arbitrary nonnegative weights | `MWISR.Approximation MWISR.tableAlgorithm` | [`MWISR.tableCertified`](Median/Table.lean) |
| Theorem 1, interior conflicts | `MWISR.InteriorApproximation MWISR.interiorTableAlgorithm` | [`MWISR.interiorTableCertified`](Median/Table.lean) |
| Theorem 1, polynomial enumeration for fixed ε | `MWISR.Enumeration MWISR.tableAlgorithm MWISR.tableEnumeration` | [`MWISR.tableEnumerationCertified`](Median/Table.lean) |
| Theorem 2, the ordinary dynamic program, the partition and both ratio bounds | `Guillotine.LogStarBound Guillotine.best` | [`Guillotine.logStarCertified`](Guillotine/LogBound.lean) |
| Theorem 2, strict cuts on labelled closed inputs | `Guillotine.ClosedRatio Guillotine.closedBest` | [`Guillotine.closedRatioCertified`](Guillotine/Closed.lean) |
| Theorem 3, rounding | `MWISR.LPApproximation MWISR.lpAlgorithm` | [`MWISR.lpCertified`](Rounding/Solution.lean) |
| Theorem 3, integrality gap | `MWISR.WeightedGap` | [`MWISR.solveWeightedGap`](LPResult.lean) |
| Corollary 33 | `MWISR.FractionalColoring` | [`MWISR.solveFractionalColoring`](LPResult.lean) |

The comparison packing in Theorem 1 and the fractional vector in Theorem 3 are quantified **after** the output has been specified. Neither one is an argument to the respective algorithm. Theorem 2 uses one partition for all assignments of weights.

## Check the statements alone

With Elan installed, run these commands from the root of the project. The first fetches just the dependencies used by the statements. The second checks the definitions and statements without importing the proofs.

```sh
lake exe cache get $(grep -h '^import Mathlib\.' Challenge.lean GuillotineStatement.lean | cut -d' ' -f2 | sort -u)
lake build Challenge GuillotineStatement
```

## Check the proofs

The project pins Lean 4.33.0 and Mathlib v4.33.0. The manifest fixes the dependency commits. From the root directory, run

```sh
lake exe cache get $(cat mathlib-modules.txt)
sh verify.sh
```

The first command fetches the cache for the imported Mathlib modules and their dependencies. With dependencies and their compiled files already present, only the second command is needed. To inspect the steps individually, run

```sh
lake build Solution
lake env lean -DwarningAsError=true Check.lean
lake env leanchecker -v --fresh Solution
```

The last command replays the declarations in a fresh environment. On a machine with limited memory, setting `LEAN_NUM_THREADS=2` reduces parallelism. [CHECKED.txt](CHECKED.txt) records the checks for this distribution. [VERIFICATION.md](VERIFICATION.md) describes the correspondence with the proof, the conventions and the scope of the running-time analysis.

## What is formalized

The proofs quantify over real coordinates and real nonnegative weights. The labelled model permits repetitions, segments and points when a shared boundary is a conflict. The interior convention requires positive area. For fixed positive ε the development bounds the number of specified table entries and search choices by a polynomial. Separate lemmas bound several integer encodings for rational weights.

The code is a mathematical specification. It uses classical choice for finite selections and, in the LP branch, an optimal fractional solution. It provides no extracted executable, verified LP implementation or count of all bit operations. The paper explains how to implement the finite selections deterministically and accounts for bit complexity.

The main approximation uses median lines. A second construction using integer scores is documented in [Grid-without-LP.md](Grid-without-LP.md). It uses the LP bound only in its analysis.

## Sources and acknowledgments

The [earlier LP formalization](https://github.com/rishigajjala/weighted-misr-lean/tree/ebbcefd45ae97912fe4a948ba6ad9845ebc11258) remains available. [LP notes](LP-notes.md) give the notation and file map for that argument. The LP proof adapts Sections 3–5 of Shira Zerbib’s [*A linear bound for piercing axis-parallel rectangles*](https://hexagonmath.org/pdf/2612.01301v1). The lower bound for the guillotine program uses the construction of Gajjala, Raman and Ray in [*Guillotine cuts for rectangle packings and independent sets*](https://arxiv.org/abs/2612.06102). All the required Lean modules are included.

OpenAI’s ChatGPT was used to develop the proofs and prepare the manuscript. OpenAI’s Codex assisted with the Lean formalization.
