module

public import MWISR.Algorithm
public import MWISR.AlgCover
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
## Fractional coloring

The integrality gap bounds the cost of fractionally covering arbitrary LP
demands by actual packings. For uniform demand, multiplying the cover by a
clique bound gives a fractional coloring. We include empty input families.
-/

noncomputable section
open Classical Finset
namespace MWISR

/-- Every feasible LP vector admits fractional coverage by packings at bounded cost. -/
theorem fractional_cover_of_target (h : TargetBound) (s : Family) (R : Rectangles)
    (x : Values) (hx : Feas s R x) :
    ∃ a : Family → ℝ, (∀ u ∈ packings s R, 0 ≤ a u) ∧
      (∑ u ∈ packings s R, a u) ≤ 262144 ∧
      ∀ i ∈ s, x i ≤ ∑ u ∈ packings s R with i ∈ u, a u := by
  apply Cover.of_prices s (packings s R) x (by norm_num)
  intro c hc
  obtain ⟨u, hu, hind, hg⟩ := weighted_gap_of_target h s R c x hc hx
  exact ⟨u, mem_filter.mpr ⟨mem_powerset.mpr hu, hind⟩, hu, hg⟩

/-- A bound on clique size implies existence of a fractional coloring of linear cost. -/
theorem fractional_coloring_of_target (h : TargetBound) (s : Family) (R : Rectangles)
    (ω : ℕ) (hω : ∀ u : Family, u ⊆ s →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → (R i).Meets (R j)) → u.card ≤ ω) :
    ∃ a : Family → ℝ, (∀ u ∈ packings s R, 0 ≤ a u) ∧
      (∑ u ∈ packings s R, a u) ≤ 262144 * (ω : ℝ) ∧
      ∀ i ∈ s, 1 ≤ ∑ u ∈ packings s R with i ∈ u, a u := by
  by_cases hzero : ω = 0
  · refine ⟨fun _ => 0, fun _ _ => le_rfl, by simp [hzero], ?_⟩
    intro i hi
    have hb := hω {i} (singleton_subset_iff.mpr hi) (by simp)
    simp [hzero] at hb
  have hpos : 0 < (ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  let x : Values := fun _ => 1 / (ω : ℝ)
  have hx : Feas s R x := by
    refine ⟨fun _ _ => div_nonneg zero_le_one hpos.le, ?_⟩
    intro p
    have hcard : (s.filter (fun i => (R i).Hit p)).card ≤ ω := by
      apply hω _ (filter_subset _ _)
      intro i hi j hj _
      exact ⟨p, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
    unfold x
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact (div_le_one hpos).mpr (by exact_mod_cast hcard)
  obtain ⟨a, ha, hsum, hcover⟩ := fractional_cover_of_target h s R x hx
  refine ⟨fun u => a u * (ω : ℝ), fun u hu => mul_nonneg (ha u hu) hpos.le, ?_, ?_⟩
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hsum hpos.le
  · intro i hi
    rw [← sum_mul]
    exact (div_le_iff₀ hpos).mp (hcover i hi)

end MWISR
