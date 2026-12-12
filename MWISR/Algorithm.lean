module

public import MWISR.AlgNested
public import MWISR.AlgRound
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
From a multiscale sampling bound to the weighted integrality gap.
The only hypothesis about the sampler is the proposition TargetBound.
No general-position or positive-area assumption is needed in this step.
-/

noncomputable section
open Classical Finset
namespace MWISR
namespace PackingLP

def masses (N : ℕ) (x : Values) : Mass :=
  fun i => ⌊(N : ℝ) * x i⌋₊

def active (s : Family) (N : ℕ) (x : Values) : Family :=
  s.filter (fun i => 0 < masses N x i)

lemma floor_depth {s : Family} {x : Values} {R : Rectangles}
    (hx : Feas s R x) (N : ℕ) : DepthAtMost (active s N x) R (masses N x) N := by
  intro p
  have ht : active s N x ⊆ s := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset (filter_subset_filter (fun i => (R i).Hit p) ht)) ?_
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ s with (R i).Hit p, (N : ℝ) * x i := by
      refine sum_le_sum ?_
      intro i hi
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hx.1 i (mem_filter.mp hi).1))
    _ ≤ (N : ℝ) := by
      rw [← mul_sum]
      simpa using mul_le_mul_of_nonneg_left (hx.2 p) (Nat.cast_nonneg (α := ℝ) N)

/-- Rounding down loses at most one copy of each rectangle. The singleton
bound on each profit and the choice N ≥ 2|s| absorb that loss. -/
lemma floor_gain {s : Family} {x c : Values} {R : Rectangles}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hx : Optimal s R c x) {N : ℕ} (hN : 2 * s.card ≤ N) :
    (N : ℝ) * gain s c x ≤
      2 * (∑ i ∈ active s N x, (masses N x i : ℝ) * c i) := by
  have hg : 0 ≤ gain s c x := sum_nonneg (fun i hi => mul_nonneg (hc i hi) (hx.1.1 i hi))
  have hl := sum_le_card_nsmul s c (gain s c x) (fun _ hi => one_profit_le hx hi)
  rw [nsmul_eq_mul] at hl
  have hnr : 2 * (s.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcard := mul_le_mul_of_nonneg_right hnr hg
  have hf : (N : ℝ) * gain s c x ≤
      (∑ i ∈ s, (masses N x i : ℝ) * c i) + ∑ i ∈ s, c i := by
    unfold gain
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    have h : (N : ℝ) * x i ≤ (masses N x i : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    linarith only [mul_le_mul_of_nonneg_right h (hc i hi)]
  have hactive : (∑ i ∈ active s N x, (masses N x i : ℝ) * c i) =
      ∑ i ∈ s, (masses N x i : ℝ) * c i := by
    apply sum_filter_of_ne
    intro i _ hn
    exact Nat.pos_of_ne_zero (fun he => hn (by rw [he, Nat.cast_zero, zero_mul]))
  rw [hactive]
  linarith only [hf, hl, hcard]

/-- Only the active set is passed to the sampler. All its multiplicities
are positive, and optimality supplies the comparison for inner families. -/
private theorem extract_optimal (h : TargetBound) (s : Family) (R : Rectangles) (c x : Values)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hx : Optimal s R c x) :
    ∃ u : Family, u ⊆ s ∧
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬(R i).Meets (R j)) ∧
      gain s c x ≤ 262144 * ∑ i ∈ u, c i := by
  let L := Nat.clog 4 (2 * s.card)
  let N : ℕ := 4 ^ L
  let t := active s N x
  let m := masses N x
  have hN : 2 * s.card ≤ N := Nat.le_pow_clog (by decide : 1 < 4) _
  have hnr : (N : ℝ) = (4 : ℝ) ^ L := by simp [N]
  have hpos : 0 < (N : ℝ) := by rw [hnr]; positivity
  have ht : t ⊆ s := filter_subset _ _
  have hct : ∀ i ∈ t, 0 ≤ c i := fun i hi => hc i (ht hi)
  have hm : ∀ i ∈ t, 0 < m i := fun _ hi => (mem_filter.mp hi).2
  have hxt : ∀ i ∈ t, 0 < x i := by
    intro i hi
    have hi' : 1 ≤ (N : ℝ) * x i := Nat.floor_pos.mp (hm i hi)
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hi') hpos.le
  have hn : Nested t R m c := nested_of_optimal hx ht hxt
  obtain ⟨z, hz, hb⟩ := h t R m c L hct hm (floor_depth hx.1 N) hn
  obtain ⟨u, hu, hdis, hg⟩ := Extraction.extract t R c z hct hz
  refine ⟨u, Subset.trans hu ht, hdis, ?_⟩
  rw [← hnr] at hb
  have he := hb.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hf : (N : ℝ) * gain s c x ≤ 2 * (∑ i ∈ t, (m i : ℝ) * c i) :=
    floor_gain hc hx hN
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, hf]

end PackingLP

/-- The target estimate implies weighted LP rounding for every feasible vector. -/
theorem weighted_gap_of_target (h : TargetBound) (s : Family) (R : Rectangles) (c x : Values)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hx : Feas s R x) :
    ∃ u : Family, u ⊆ s ∧
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬(R i).Meets (R j)) ∧
      gain s c x ≤ 262144 * ∑ i ∈ u, c i := by
  obtain ⟨y, hy⟩ := PackingLP.exists_optimal s R c
  obtain ⟨u, hu, hdis, hgain⟩ := PackingLP.extract_optimal h s R c y hc hy
  exact ⟨u, hu, hdis, (hy.2 x hx).trans hgain⟩

end MWISR
