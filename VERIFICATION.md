# Reading the formal proof

The numbering follows the manuscript of 12 December 2026. The main specifications are [Challenge.lean](Challenge.lean) and [GuillotineStatement.lean](GuillotineStatement.lean). [Check.lean](Check.lean) checks the indicated types, including the choice of algorithm.

## What the quantifiers say

An input in `MWISR` is a finite set of natural-number labels, a function assigning a rectangle to each label, and a function assigning a weight to each label. Off-input function values are irrelevant to the specifications. Two different labels may describe the same rectangle. In the default convention any common point is a conflict. In the interior convention each rectangle has positive area and only common interior points count as conflicts.

Theorem 1 uses a single function of ε and the input. For every positive ε and all nonnegative weights, its answer is an independent subset of the input and has weight at least $w(I)/(2+\varepsilon)$ for **each** independent subset $I$. Taking an optimal $I$ gives the paper's statement. The function is not given a comparison packing. The algorithms for the two intersection conventions have separate names.

Theorem 2 optimizes over a finite geometric family. A legal split has a common coordinate separating the projections of its two children. Empty children can be suppressed. A split between nonempty children lies inside the current sheet because every rectangle has positive area. The specification allows touching at the boundary and unsplit singleton leaves. It takes maxima over finite sets only in the definitions of the two benchmarks. The algorithm `best` evaluates a table on the input endpoints.

Theorem 3 compares a packing with every feasible fractional vector. In particular, the vector can be optimal. The choice of an optimum inside `lpAlgorithm` is distinct from the universally quantified comparison vector. [Rounding/Solution.lean](Rounding/Solution.lean) proves the guarantee for any choice of an optimal vector.

## Theorem 1. Modified guillotine dynamic program

Start with [Median/Table.lean](Median/Table.lean). `tableAlgorithm` ranks the endpoints and runs the method with a finite global table and a finite table of local regions. `tableOutput` identifies the result with the simpler recurrence. Its proof uses [Layer/Cache.lean](Layer/Cache.lean) and [Upper/Solve.lean](Upper/Solve.lean). The ratio proof in [Median/Prices.lean](Median/Prices.lean) combines `GridMW.supplied` with `MWISR.menu_correct`.

| Manuscript | Where to check the construction |
| --- | --- |
| 1.4. Boundary conventions | [OpenInput/Equivalence.lean](OpenInput/Equivalence.lean), [OpenInput/Order.lean](OpenInput/Order.lean). Endpoint order, including ties, determines the integer inputs. `tableOrder` proves equality of the final outputs under the same comparisons. |
| 3. Covering points | [Median/Line.lean](Median/Line.lean), [Median/Divide.lean](Median/Divide.lean), [Median/Prices.lean](Median/Prices.lean). One increment per label, zero allowed. Each vertical line has a covering cost bounded by a packing on it. At one depth the comparison packings on different lines are disjoint. |
| 4. Weight groups and values | [Markers/Tuning.lean](Markers/Tuning.lean), [Global/Groups.lean](Global/Groups.lean), [Global/Choices.lean](Global/Choices.lean), [CoarseGrid/Solution.lean](CoarseGrid/Solution.lean), [Inner/Rounding.lean](Inner/Rounding.lean). The key inequality for an ordinary comparison of weight $a>0$ and reserved price $p$ is $V\ge (1-2\alpha)a+p$. This is a combined value bound after rounding. |
| 5–7. Two partitions | [Bands/Partition.lean](Bands/Partition.lean), [Bands/Large.lean](Bands/Large.lean), [Double/Total.lean](Double/Total.lean), [Global/Compare.lean](Global/Compare.lean). The construction proves the hypotheses of the incidence count. `root_union` pays for rectangles missing in both orders. Only the analysis chooses the comparison packing and the favorable trial. |
| 8. Short lists | [Sweep/Solution.lean](Sweep/Solution.lean), [Separator/Solution.lean](Separator/Solution.lean), [Small/Solution.lean](Small/Solution.lean). The separator in the proof justifies one of the finitely enumerated choices. Each recursive comparison has at most two thirds as many ordinary members. The base case maximizes protected value by cuts with at most one ordinary member fixed. |
| 9. Reducing contact depth | [Net/Solution.lean](Net/Solution.lean), [Glue/Deletion.lean](Glue/Deletion.lean). The development constructs its own layered order and proves the deletion and separator bounds. It only requires independence of the protected blocks in the comparison. |
| 10–12. Regions and representative placements | [Faces/Solution.lean](Faces/Solution.lean), [Library/Rank.lean](Library/Rank.lean), [Layer/Algorithm.lean](Layer/Algorithm.lean), [Layer/Solution.lean](Layer/Solution.lean). The proofs cover the regions, corner permissions, incoming-side tests and replacement of records. A large child is retained in full. [Glue/Local.lean](Glue/Local.lean) combines the losses. |

The parameter in the proof is $\alpha=1/(\lceil10(2+\varepsilon)/\varepsilon\rceil+21)$. It is rational for every choice of ε. The global recurrence reverses the paper's group indices, so its stage zero is the empty table of lighter groups. Strict subboxes are ordered by the number of grid boxes they contain. This lets the proof avoid comparisons of areas.

The proof in [Median/Prices.lean](Median/Prices.lean) gives at most $n$ covering increments and total mass at most $(1+\lceil\log_2 n\rceil)\mathrm{OPT}$. The code combines points that meet the same set of labels. It can include zero-price representatives of other grid rows, at most $n^2$ rows in all. The interface in [Markers/Guarantee.lean](Markers/Guarantee.lean) permits any supplied point cover of cost at most $\max\{2^{21},1+\lceil\log_2 n\rceil\}\mathrm{OPT}$. This is at most $D^3\mathrm{OPT}$. This leaves room for other constructions. The median proof has no need for the integrality gap.

There are two additional implementations of the initial cover. `MWISR.certified` uses an optimal dual solution, and `MWISR.integerGridCertified` uses [integer scores](Grid-without-LP.md). Both pass through the same comparison theorem. For the main result use `tableCertified`.

## Theorem 2. Tight guillotine bound

[Guillotine/LogBound.lean](Guillotine/LogBound.lean) proves the exact statement `LogStarBound best`. It includes equality with the best guillotine value, a coloring chosen without weights, the weighted bound for an arbitrary comparison packing of size $s$, the bound for the full input of size $n$, and the matching family at every positive size. In ratio form it proves an upper bound $C(1+\log^* n)$ for one absolute $C$ whenever $\mathrm{OPT}>0$. For each $n\ge 1$, a unit-weight instance with all $4n$ side coordinates distinct attains at least $(1+\log^* n)/16$. It needs at least $(1+\log^* n)/16$ colors, even allowing the classes to overlap.

1. [Guillotine/DP.lean](Guillotine/DP.lean) proves exact optimization among separable subfamilies. [Guillotine/DPTable.lean](Guillotine/DPTable.lean) bounds the number of boxes by $(2n)^4$ and the total number of possible choices by $(2n)^4(5n+1)$.
2. [Guillotine/Core.lean](Guillotine/Core.lean) identifies an obstruction to separation. An inclusion-minimal nonseparable family has more than one member and covers both open projections of its bounding box. [Guillotine/Forests.lean](Guillotine/Forests.lean) constructs the row forests. [Guillotine/Ordinary.lean](Guillotine/Ordinary.lean) verifies the cuts at the ordinary nodes.
3. [Guillotine/Pass.lean](Guillotine/Pass.lean) records the conditions that must hold when a plan is used at an ancestor. [Guillotine/Palette.lean](Guillotine/Palette.lean) proves the coloring step. [Guillotine/Tower.lean](Guillotine/Tower.lean) handles iteration. If $T_0=1$ and $T_{i+1}=2^{T_i}$, one round reduces a row bound of $512(T_{i+1}+10)^2$ to $512(T_i+10)^2$. [Guillotine/LogHeight.lean](Guillotine/LogHeight.lean) proves that $\log^* n\le t$ exactly when $n\le T_t$. The proof also covers the empty input.
4. [Guillotine/Results.lean](Guillotine/Results.lean) selects a single color for each rectangle and then a heaviest color class. [Guillotine/Sharp.lean](Guillotine/Sharp.lean) imports the earlier lower-bound construction. [Guillotine/StrictTransport.lean](Guillotine/StrictTransport.lean) proves that the integer perturbation preserves separability in both directions for every subset.
5. [Guillotine/ClosedExact.lean](Guillotine/ClosedExact.lean) and [Guillotine/Closed.lean](Guillotine/Closed.lean) treat the labelled, closed-input convention. These functions optimize among trees with a strict gap at each nontrivial cut. For coincident rectangles the heaviest original label is available. Under ties a cut along a shared coordinate can disappear. The strict-cut upper guarantee still holds against every closed-disjoint comparison, including points and segments.

## Theorem 3. Clique LP

[LPResult.lean](LPResult.lean) proves the integrality gap, fractional cover and fractional coloring. [LPGrid/Solution.lean](LPGrid/Solution.lean) gives finite tests for labels and scales. [LPShare/Cache.lean](LPShare/Cache.lean) evaluates the share recurrence. [Rounding/Solution.lean](Rounding/Solution.lean) proves feasibility and the factor $262144=2^{18}$. The lower bound approaching $5/2$ is an external result cited in the paper. It is not a claim of this formalization.

## Complexity and scope

The two equalities connecting the stored tables to the recurrences hold on every input. [Median/Trace.lean](Median/Trace.lean) and [Upper/Trace.lean](Upper/Trace.lean) define the count used in `Enumeration`. [Growth/Entries.lean](Growth/Entries.lean) and [Growth/Global.lean](Growth/Global.lean) bound it. For each fixed positive ε a **single** exponent works for all inputs, independently of their coordinates and the spread of the weights. [Small/Size.lean](Small/Size.lean) bounds the intermediate trial menus and the recursive calls. [Layer/Costs.lean](Layer/Costs.lean) and [Layer/Powers.lean](Layer/Powers.lean) bound the records, designations and tables.

The trace charges defined finite objects, including repeated recursive trials. The cost of evaluating a predicate, handling ties, scanning a list or doing arithmetic is not measured instruction by instruction. [Median/Bits.lean](Median/Bits.lean), [WeightBits/Coordinates.lean](WeightBits/Coordinates.lean) and [Rounding/Limits.lean](Rounding/Limits.lean) give separate size bounds using rational encodings or integer ranks. The rounding stage bounds the common denominator exponent of the shares by $(2^{L+1}-1)(10+2L)$ for $N=4^L$.

The geometric development sometimes uses larger bounds than the short proof in the paper. In particular it uses a layered construction with bound 128, permits up to 16 marked cells per tuple block and bounds bag sizes by $b_0=2,\ b_{t+1}=128b_t^2$. The accuracy parameter fixes the number of layers. These constants affect the running-time exponent, while the global approximation guarantee is unchanged.

The files use classical selection. The comparison geometry and the deletion and separator witnesses appear in the proof of the guarantee. They are not inputs to the algorithm. An extracted implementation, LP solver and complete machine-level time analysis are outside the formal statements.

## Provenance

The `MWISR` modules build on the authors' earlier [weighted LP formalization](https://github.com/rishigajjala/weighted-misr-lean/tree/ebbcefd45ae97912fe4a948ba6ad9845ebc11258). The modules in `AxisParallelGuillotineCuts/Analysis` come from the lower-bound formalization for Gajjala, Raman and Ray, [Guillotine cuts for rectangle packings and independent sets](https://arxiv.org/abs/2612.06102). The included subset uses the base-two iteration. Several tactic imports were narrowed and the optional natural-logarithm corollaries were omitted. The proof for the present paper connects these examples to the same separation relation as the upper bound. No local copies of those other projects are required for a build.
