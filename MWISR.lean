module

public import MWISR.Sampling
public import MWISR.AlgFractional

@[expose] public section

/-!
# The weighted clique LP and fractional coloring

Based on the earlier LP formalization by Rishikesh Gajjala, Pramaana Labs.

These statements cover the integrality gap and fractional coloring, over
real inputs. The running time analysis for rational data is in the paper.
The point constraints and disjointness are expanded in the first statement.
-/

noncomputable section
open Classical Finset
namespace MWISR

/-- For any feasible point-LP solution, some packing achieves at least
1/262144 of its weight. The coordinates, weights, and fractions are real. -/
theorem weighted_gap (s : Family) (R : Rectangles) (c x : Values)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hpoint : ∀ p : Point, (∑ i ∈ s with (R i).Hit p, x i) ≤ 1) :
    ∃ u : Family, u ⊆ s ∧
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬∃ p : Point, (R i).Hit p ∧ (R j).Hit p) ∧
      (∑ i ∈ s, c i * x i) ≤ 262144 * ∑ i ∈ u, c i :=
  weighted_gap_of_target sampling s R c x hc ⟨hx,hpoint⟩

/-- Every feasible demand vector can be covered by nonnegative weights on
actual packings of total weight at most 262144. -/
theorem fractional_cover (s : Family) (R : Rectangles) (x : Values) (hx : Feas s R x) :
    ∃ a : Family → ℝ, (∀ u ∈ packings s R, 0 ≤ a u) ∧
      (∑ u ∈ packings s R, a u) ≤ 262144 ∧
      ∀ i ∈ s, x i ≤ ∑ u ∈ packings s R with i ∈ u, a u :=
  fractional_cover_of_target sampling s R x hx

/-- If every clique has at most ω rectangles, there is a fractional
coloring of total weight at most 262144 times ω. -/
theorem fractional_coloring (s : Family) (R : Rectangles)
    (ω : ℕ) (hω : ∀ u : Family, u ⊆ s →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → (R i).Meets (R j)) → u.card ≤ ω) :
    ∃ a : Family → ℝ, (∀ u ∈ packings s R, 0 ≤ a u) ∧
      (∑ u ∈ packings s R, a u) ≤ 262144 * (ω : ℝ) ∧
      ∀ i ∈ s, 1 ≤ ∑ u ∈ packings s R with i ∈ u, a u :=
  fractional_coloring_of_target sampling s R ω hω

end MWISR
