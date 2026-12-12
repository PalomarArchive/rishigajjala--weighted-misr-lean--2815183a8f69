# Weighted maximum independent set of rectangles

**Rishikesh Gajjala, Pramaana Labs**

Read [Challenge.lean](Challenge.lean) to check the mathematical statements. It imports only Mathlib. It defines closed axis-parallel rectangles, the point LP and disjoint subfamilies, then states three propositions. [Solution.lean](Solution.lean) proves those propositions using the same definitions.

The main result applies to any nonnegative real weights and any feasible point-LP solution. Some disjoint subfamily earns at least $1/2^{18}$ of the fractional weight. The same constant bounds the ratio of fractional chromatic number to clique number. The manuscript *A constant-factor approximation for maximum weight independent set of rectangles* gives the polynomial running time for rational inputs.

## Checking the statements alone

Install [elan](https://github.com/leanprover/elan), clone this repository, and run the following commands in its root. Lean 4.33.0 and Mathlib v4.33.0 are pinned. The first run fetches dependencies.

```sh
lake exe cache get $(grep '^import Mathlib\.' Challenge.lean | cut -d' ' -f2)
lake build Challenge
```

This checks only the statement file and its dependencies. The proofs are checked separately.

## Checking the proofs

```sh
lake exe cache get $(grep -h '^import Mathlib\.' Challenge.lean MWISR/*.lean | cut -d' ' -f2 | sort -u)
lake build Solution
lake env lean Check.lean
lake env leanchecker -v Challenge MWISR Solution
```

The cache commands use a POSIX shell. The simpler `lake exe cache get` also works and fetches more of Mathlib. The project pins dependencies in `lake-manifest.json`. No local paths or compiled project files are required.

For a full replay from an empty environment, run `lake env leanchecker -v --fresh Solution`.

The last two commands in the block inspect the public statements and replay the declarations with Lean's kernel. The expected axiom set for each challenge solution and each underlying theorem is `[propext, Classical.choice, Quot.sound]`. In particular, no placeholder proof or unproved geometric or rounding lemma is needed. The replay uses the same Lean kernel that checks the original proofs.

## Statements and proofs

| Proposition in [Challenge.lean](Challenge.lean) | Proof in [Solution.lean](Solution.lean) | Theorem in [MWISR.lean](MWISR.lean) |
|---|---|---|
| `WeightedGap` | `solveWeightedGap` | `weighted_gap` |
| `FractionalCover` | `solveFractionalCover` | `fractional_cover` |
| `FractionalColoring` | `solveFractionalColoring` | `fractional_coloring` |

* `MWISR.weighted_gap` quantifies over a finite index set, closed rectangles with real coordinates, real nonnegative weights, and every feasible point-LP vector. It produces a subset of the input with no common point between distinct selected rectangles. Its weight multiplied by 262144 is at least the LP vector's value. The proof first optimizes on the full instance.
* `MWISR.fractional_cover` covers any feasible LP demand vector by nonnegative weights on actual packings of total weight at most 262144. The proof uses a minimum of squared coverage deficits.
* `MWISR.fractional_coloring` takes a bound ω on the size of every clique and covers every rectangle by packings of total weight at most 262144ω. Coverage at each rectangle is at least one.

In [Challenge.lean](Challenge.lean), an index is a natural number. All substantive quantifiers are restricted to the given finite family. Rectangles are pairs of real closed intervals with ordered endpoints. Different indices can have identical data. Both intervals can have length zero. `Box.Hit` uses weak inequalities at both ends. `Box.Meets` means that there exists a common point. The feasibility condition `Feas` quantifies over the entire real plane. There are no constraints on aspect ratios, input depth, or weight ratios.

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

The development establishes mathematical existence. It does not extract executable machine code, formalize the complexity of linear programming, or prove a running-time bound inside Lean.

## Attribution

The proof adapts Shira Zerbib’s [*A linear bound for piercing axis-parallel rectangles*](https://hexagonmath.org/pdf/2612.01301v1), Sections 3–5. Her Lemmas 6 and 7 and estimate (4) give the geometric ingredients. Her Lemmas 9 and 10 give the double count and the allocation argument. Her Lemma 8 bounds intersecting pairs. The weighted extension uses an LP replacement argument, an endpoint condition for directed intersections and a separate estimate for contained rectangles. The scale test here uses the full family at each scale.

OpenAI’s Codex proposed the weighted extension and assisted in developing and checking the proof and writing the Lean formalization.
