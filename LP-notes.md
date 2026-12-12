# The clique LP

The [standalone statements](Challenge.lean) use labelled inputs under both conventions. [Audit/Clique.lean](Audit/Clique.lean) connects them to the results below.

[RectangleModel.lean](RectangleModel.lean) states the gap and coloring results. [LPResult.lean](LPResult.lean) connects them to the proofs in [MWISR.lean](MWISR.lean). [Rounding/Solution.lean](Rounding/Solution.lean) proves the guarantee for the rounding algorithm, and [Rounding/Limits.lean](Rounding/Limits.lean) bounds the arithmetic precision used in the rounding stage.

## Statements and proofs

| Proposition in [RectangleModel.lean](RectangleModel.lean) | Proof in [LPResult.lean](LPResult.lean) | Theorem in [MWISR.lean](MWISR.lean) |
|---|---|---|
| `WeightedGap` | `solveWeightedGap` | `weighted_gap` |
| `FractionalCover` | `solveFractionalCover` | `fractional_cover` |
| `FractionalColoring` | `solveFractionalColoring` | `fractional_coloring` |

* `MWISR.weighted_gap` quantifies over a finite index set, closed rectangles with real coordinates, real nonnegative weights, and every feasible point-LP vector. It produces a subset of the input with no common point between distinct selected rectangles. Its weight multiplied by 262144 is at least the LP vector's value. The proof first optimizes on the full instance.
* `MWISR.fractional_cover` covers any feasible LP demand vector by nonnegative weights on actual packings of total weight at most 262144. The proof uses a minimum of squared coverage deficits.
* `MWISR.fractional_coloring` takes a bound ω on the size of every clique and covers every rectangle by packings of total weight at most 262144ω. Coverage at each rectangle is at least one.

In [RectangleModel.lean](RectangleModel.lean), an index is a natural number. All substantive quantifiers are restricted to the given finite family. Rectangles are pairs of real closed intervals with ordered endpoints. Different indices can have identical data. Both intervals can have length zero. `Box.Hit` uses weak inequalities at both ends. `Box.Meets` means that there exists a common point. The feasibility condition `Feas` quantifies over the entire real plane. There are no constraints on aspect ratios, input depth, or weight ratios.

## Dependency map

| Manuscript step | Files in `MWISR/` |
|---|---|
| Intermediate definitions and statements | `Base`, `Interface` |
| Real optimum, replacement inequality, integer masses | `AlgOptimal`, `AlgNested`, `Algorithm` |
| Labels, witnesses, scale assignment, local depth and crossing bound | `GeoBasic`, `GeoLabels`, `GeoRemoval`, `GeoCrossings`, `Geometry` |
| Classification of intersections | `GeoPairs` |
| Construction and bounds for the portions | `ShareGeometry`, `ShareLoad`, `ShareStep`, `ShareStages`, `Shares` |
| Common sign and position | `TickDefs`, `TickSingle`, `Ticks` |
| Per-pair coverage and the four sums | `ChargeDefs`, `ChargePair`, `ChargeCover`, `ChargeSum`, `ChargeOuter`, `ChargeGlobal` |
| Scaling and averaging, unconditional sampling statement | `Average`, `Sampling` |
| Rounding and deletion | `AlgRound`, `Algorithm` |
| Fractional cover and coloring | `AlgCover`, `AlgFractional` |

In particular, `TargetBound` is an intermediate proposition defined in `Base` and proved as `MWISR.sampling`. The final theorem has no hypothesis requiring the reader to supply it. Similarly `MWISR.geometry` and `MWISR.shares_exist` construct the two intermediate certificates.

## Notation

| Manuscript | Lean | Meaning |
|---|---|---|
| $w_R$ | `c i` | Weight of rectangle $R$ with index $i$ |
| $x_R$ | `x i` | Fraction in the point LP |
| $m_R$ | `m i` | Integer mass after scaling and rounding |
| $V, W$ | `w`, `W` | Scales, both powers of four |
| $+$ | `true` | Vertical direction |

The proofs distinguish the existence statement from the rounding algorithm. The optimal LP solution is chosen mathematically. The Lean development does not implement an LP solver.

## Attribution

The proof adapts Shira Zerbib’s [*A linear bound for piercing axis-parallel rectangles*](https://hexagonmath.org/pdf/2612.01301v1), Sections 3–5. Her Lemmas 6 and 7 and estimate (4) give the geometric ingredients. Her Lemmas 9 and 10 give the double count and the allocation argument. Her Lemma 8 bounds intersecting pairs. The weighted extension uses an LP replacement argument, an endpoint condition for directed intersections and a separate estimate for contained rectangles. The scale test here uses the full family at each scale.

OpenAI’s Codex proposed the weighted extension and assisted in developing and checking the proof and writing the Lean formalization.
