module

public import MWISR.Base
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
## From profit inequalities to an actual fractional cover

For a finite collection of sets, suppose that for every nonnegative price
vector one set collects at least a specified fraction of the priced demand.
We give a direct compactness argument for the corresponding fractional
cover. Minimize the sum of squared positive deficits. At a strictly positive
minimum the deficits themselves provide prices, and taking a small step
towards a set returned for those prices strictly decreases the objective.
-/

noncomputable section
open Classical Finset
namespace MWISR.Cover

def coverage (P : Finset Family) (a : Family → ℝ) : Values :=
  fun i => ∑ u ∈ P with i ∈ u, a u

def candidates (P : Finset Family) (K : ℝ) : Set (Family → ℝ) :=
  {a | ∀ u, a u ∈ Set.Icc 0 K} ∩ {a | (∑ u ∈ P, a u) ≤ K}

def deficit (x y : Values) : Values := fun i => max 0 (x i - y i)

def objective (s : Family) (x y : Values) : ℝ :=
  ∑ i ∈ s, (deficit x y i)^2

private lemma best_candidate (s : Family) (P : Finset Family) (x : Values)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ a ∈ candidates P K, ∀ b ∈ candidates P K,
      objective s x (coverage P a) ≤ objective s x (coverage P b) := by
  have hcompact : IsCompact (candidates P K) := by
    apply IsCompact.inter_right
    · exact isCompact_pi_infinite (X := fun _ : Family => ℝ)
        (s := fun _ => Set.Icc 0 K) (fun _ => isCompact_Icc)
    · apply isClosed_le _ continuous_const
      exact continuous_finsetSum P (fun u _ => continuous_apply u)
  have hn : (candidates P K).Nonempty :=
    ⟨fun _ => 0, fun _ => ⟨le_rfl, hK⟩, by simpa using hK⟩
  have hcont : Continuous (fun a => objective s x (coverage P a)) := by
    unfold objective
    apply continuous_finsetSum
    intro i _
    have hi : Continuous (fun a => coverage P a i) :=
      continuous_finsetSum _ (fun u _ => continuous_apply u)
    exact (continuous_const.max (continuous_const.sub hi)).pow 2
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hn hcont.continuousOn
  exact ⟨a, ha, fun _ hb => hmin hb⟩

def blend {α : Type} (t : ℝ) (a b : α → ℝ) : α → ℝ :=
  fun u => (1 - t) * a u + t * b u

private lemma blend_admissible {P : Finset Family} {K t : ℝ} {a b : Family → ℝ}
    (ha : a ∈ candidates P K) (hb : b ∈ candidates P K) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    blend t a b ∈ candidates P K := by
  have h : ∀ v w : ℝ, v ≤ K → w ≤ K → (1 - t) * v + t * w ≤ K := by
    intro v w hv hw
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hw ht]
  constructor
  · intro u
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (ha.1 u).1)
      (mul_nonneg ht (hb.1 u).1), h _ _ (ha.1 u).2 (hb.1 u).2⟩
  · change (∑ u ∈ P, ((1 - t) * a u + t * b u)) ≤ K
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact h _ _ ha.2 hb.2

private lemma coverage_blend (P : Finset Family) (t : ℝ) (a b : Family → ℝ) :
    coverage P (blend t a b) = blend t (coverage P a) (coverage P b) := by
  funext i
  simp only [coverage, blend, sum_add_distrib, mul_sum]

private lemma change_bound (x y z t : ℝ) :
    (max 0 (x - ((1 - t) * y + t * z)))^2 ≤
      (max 0 (x - y))^2 + 2 * t * (max 0 (x - y) * (y - z)) + t^2 * (y - z)^2 := by
  have h : x - ((1 - t) * y + t * z) ≤ max 0 (x - y) + t * (y - z) := by
    linarith only [le_max_right (0 : ℝ) (x - y)]
  calc
    _ ≤ (max 0 (x - y) + t * (y - z))^2 := by
      rcases le_total (x - ((1 - t) * y + t * z)) 0 with h0 | h0
      · rw [max_eq_left h0, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · rw [max_eq_right h0]
        exact (sq_le_sq₀ h0 (h0.trans h)).mpr h
    _ = _ := by ring

private lemma improve (s : Family) (x y z : Values)
    (hpos : 0 < objective s x y)
    (hprice : gain s (deficit x y) x ≤ gain s (deficit x y) z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ objective s x (blend t y z) < objective s x y := by
  let c := deficit x y
  let D := objective s x y
  let S := ∑ i ∈ s, (y i - z i)^2
  have hD : 0 < D := hpos
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
  -- The price inequality makes the linear term at most −2tD.
  have hlin : (∑ i ∈ s, c i * (y i - z i)) ≤ -D := by
    have hid : (∑ i ∈ s, c i * (y i - z i)) =
        gain s c x - gain s c z - D := by
      unfold gain D objective
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro i _
      unfold c deficit
      rcases le_total (x i - y i) 0 with h | h
      · rw [max_eq_left h]
        ring
      · rw [max_eq_right h]
        ring
    rw [hid]
    change gain s c x ≤ gain s c z at hprice
    linarith only [hprice]
  -- Choose t so that the quadratic correction t²S is at most tD.
  let t := D / (D + S)
  have hden := add_pos_of_pos_of_nonneg hD hS
  have ht : 0 < t := div_pos hD hden
  have ht' : t ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_right hS)
  have hquad : t^2 * S ≤ t * D := by
    have hts : t * S ≤ D := by
      calc
        _ ≤ t * (D + S) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD.le) ht.le
        _ = D := div_mul_cancel₀ _ hden.ne'
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hts ht.le
  have hstep : objective s x (blend t y z) ≤
      D + 2 * t * (∑ i ∈ s, c i * (y i - z i)) + t^2 * S := by
    unfold D objective S
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => change_bound (x i) (y i) (z i) t)
  refine ⟨t, ht.le, ht', ?_⟩
  change objective s x (blend t y z) < D
  linarith only [hstep, mul_le_mul_of_nonneg_left hlin ht.le, hquad, mul_pos ht hD]

/-- Weighted lower bounds against all nonnegative prices give a fractional cover. -/
theorem of_prices (s : Family) (P : Finset Family) (x : Values) {K : ℝ}
    (hK : 0 ≤ K) (oracle : ∀ c : Values, (∀ i ∈ s, 0 ≤ c i) →
      ∃ u ∈ P, u ⊆ s ∧ gain s c x ≤ K * ∑ i ∈ u, c i) :
    ∃ a : Family → ℝ, (∀ u ∈ P, 0 ≤ a u) ∧ (∑ u ∈ P, a u) ≤ K ∧
      ∀ i ∈ s, x i ≤ ∑ u ∈ P with i ∈ u, a u := by
  obtain ⟨a, ha, hmin⟩ := best_candidate s P x hK
  let y := coverage P a
  let c := deficit x y
  refine ⟨a, fun u _ => (ha.1 u).1, ha.2, ?_⟩
  intro i hi
  change x i ≤ y i
  by_contra! hx
  have hpos : 0 < objective s x y := by
    apply sum_pos' (fun _ _ => sq_nonneg _)
    have hd : 0 < deficit x y i :=
      (sub_pos.mpr hx).trans_le (le_max_right _ _)
    exact ⟨i, hi, pow_pos hd 2⟩
  obtain ⟨u, hu, hus, hprofit⟩ := oracle c (fun _ _ => le_max_left _ _)
  -- Spend the full budget on u, then mix this assignment with the minimizer.
  let b : Family → ℝ := fun v => if v = u then K else 0
  have hb : b ∈ candidates P K := by
    constructor
    · intro v
      unfold b
      split
      · exact ⟨hK, le_rfl⟩
      · exact ⟨le_rfl, hK⟩
    · change (∑ v ∈ P, if v = u then K else 0) ≤ K
      rw [sum_ite_eq', ite_eq_left hu]
  have hprice : gain s c x ≤ gain s c (coverage P b) := by
    refine hprofit.trans (le_of_eq ?_)
    calc
      _ = ∑ j ∈ s with j ∈ u, K * c j := by rw [filter_mem_eq_of_subset hus, mul_sum]
      _ = gain s c (coverage P b) := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro j _
        unfold coverage b
        rw [sum_ite_eq']
        by_cases hj : j ∈ u <;> simp [hu, hj, mul_comm]
  obtain ⟨t, ht, ht', hless⟩ := improve s x y (coverage P b) hpos hprice
  have hl := hmin _ (blend_admissible ha hb ht ht')
  rw [coverage_blend] at hl
  exact hless.not_ge hl

end MWISR.Cover
