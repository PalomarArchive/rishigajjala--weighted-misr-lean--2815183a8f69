module

public import CoreProofs
public import Audit.TwoPlus
public import Audit.Sharp
public import Audit.Clique

@[expose] public section

/-!
# Weighted rectangle packing

The functions in the three definition slots are the programs `Article.table`
in `Audit.TwoPlus`, `Article.dp` in `Audit.Slicing` and `Article.rounded` in
`Audit.Clique`. Each of the five theorem signatures below also occurs in
the independent statement file `Challenge.lean`.
-/
noncomputable section
namespace Article
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false

section
open GridMW

/-- The chosen answer comes from a specific trial in one of the two orientations.
In either orientation every selected label has a positive group number. -/
private lemma visible_label {A : Board} {i : ℕ} (ok : A.Valid) (hi : i ∈ A.solve MWISR.menu) :
    0 < A.w i ∧ A.visible i := by
  have ne : (A.results MWISR.menu).Nonempty :=
    ⟨_,first_mem A _ ok.scales.trials⟩
  obtain ⟨r,hr,m⟩ := mem_biUnion.mp
    (show A.solve MWISR.menu ∈ A.results MWISR.menu from A.pick_mem ne)
  have h := mem_range.mp hr
  have b := ok.validTrial h
  have tagged : i ∈ A.labels ∧ 0 < (A.trial r).tag i := by
    rcases mem_insert.mp m with e|e
    · rw [e] at hi
      have legal := matrix_valid ok b MWISR.menu_correct le_rfl _ ok.enclosing (Bands.brefl _)
      exact ⟨legal.sub hi,(legal.tags i hi).1⟩
    · rw [mem_singleton.mp e] at hi
      have legal := matrix_valid ok.transpose b.transpose MWISR.menu_correct le_rfl _
        ok.transpose.enclosing (Bands.brefl _)
      exact ⟨legal.sub hi,(legal.tags i hi).1⟩
  exact ⟨ok.weights _ tagged.1,((ok.kept_iff h tagged.1).mp tagged.2).1⟩

/-- Filtering zero weights can only make the lower cutoff stricter. -/
private lemma weight_floor {ε : ℝ} (he : 0 < ε) {s : MWISR.Family}
    {R : MWISR.Rectangles} {w : MWISR.Values} {i : ℕ}
    (hi : i ∈ MWISR.medianAlgorithm ε s R w) :
    0 < w i ∧ ∀ j ∈ s, tolerance ε * w j ≤ (s.card : ℝ) * w i := by
  let t := positive s w
  by_cases ne : t.Nonempty
  · have hw : ∀ i ∈ t, 0 < w i := fun _ m => (mem_filter.mp m).2
    have prices := LineCover.feasible (R := R) ne hw
    let A := build t R w (LineCover.prices t R w) (parameters (tolerance ε) t.card)
    obtain ⟨hp,hq,_⟩ := choose_tolerance he
    have ok : A.Valid := build_valid_prices (scale_valid _ hp hq.le) hw prices.nonneg prices.cover
    rw [show MWISR.medianAlgorithm ε s R w = A.solve MWISR.menu from ite_eq_left ne] at hi
    obtain ⟨pos,vis⟩ := visible_label ok hi
    refine ⟨pos,fun j hj => ?_⟩
    have up : w j ≤ A.best := by
      by_cases h : 0 < w j
      · exact A.le_top (mem_filter.mpr ⟨hj,h⟩)
      · exact (le_of_not_gt h).trans ok.top_pos.le
    have size : A.labels.card ≤ s.card := card_filter_le _ _
    exact (mul_le_mul_of_nonneg_left up hp.le).trans
      (vis.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos.le))
  · rw [show MWISR.medianAlgorithm ε s R w = ∅ from ite_eq_right ne] at hi
    exact (notMem_empty _ hi).elim

theorem modified_table (ε : ℝ) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1/20 ∧ 10*(2+ε)*α < ε ∧
    ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      Packing c F (table ε c F w) ∧
      OPT c F w / (2+ε) ≤ weight w (table ε c F w) ∧
      ∀ i ∈ table ε c F w, 0 < extend w i ∧
        ∀ j ∈ F.ids, α * extend w j ≤ (F.ids.card : ℝ) * extend w i := by
  obtain ⟨hp,hq,ht⟩ := choose_tolerance he
  refine ⟨tolerance ε,hp,hq,ht,?_⟩
  intro c F v w hw
  obtain ⟨p,val⟩ := theorem1 ε he c F v w hw
  refine ⟨p,val,?_⟩
  intro i hi
  cases c with
  | closed =>
    rw [table,MWISR.table_eq] at hi
    exact weight_floor he hi
  | interior =>
    rw [table,MWISR.interior_table_eq] at hi
    exact weight_floor he hi

end

theorem guillotine_bounds :
    ∃ L : ℕ → ℕ, Star L ∧
      (∃ C : ℕ, 0 < C ∧
        (∀ F, Valid interior F → Packing interior F F.ids →
          Partition F (C * (1 + L F.ids.card))) ∧
        (∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
          (∀ P, Packing c F P →
            weight w P ≤ ↑(C * (1 + L P.card)) * OPTg c boundary F w) ∧
          (0 < OPT c F w → 0 < OPTg c boundary F w ∧
            OPT c F w / OPTg c boundary F w ≤ ↑(C * (1 + L F.ids.card))))) ∧
      (∀ n : ℕ, 0 < n →
        ∃ F, F.ids.card = n ∧ Valid interior F ∧ Packing closed F F.ids ∧
          (∀ c, OPT c F (ones F) = ↑n ∧ 0 < OPTg c boundary F (ones F) ∧
            ((1 + L n : ℕ) : ℝ) / 16 ≤ OPT c F (ones F) / OPTg c boundary F (ones F)) ∧
          ∀ k, Partition F k → 1 + L n ≤ 16 * k) := by
  exact ⟨Guillotine.logStar,theorem2⟩

theorem ordinary_dp :
    ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      Packing c F (dp c F w) ∧ Slices (policy c) F (dp c F w) ∧
      weight w (dp c F w) = OPTg c (policy c) F w ∧
      ((∀ i ∈ F.ids, ∀ j ∈ F.ids, i ≠ j →
        ∀ d, endAt d (F.box i) ≠ startAt d (F.box j)) →
        weight w (dp c F w) = OPTg c boundary F w) := by
  intro c F v w hw
  obtain ⟨p,t,e⟩ := exact_policy c F v w hw
  refine ⟨p,t,e,fun no => e.trans ?_⟩
  cases c with
  | closed => exact exact_untied no closed w
  | interior => rfl

theorem clique_lp :
    ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      Packing c F (rounded c F w) ∧
      ∃ x : Weights F, Feasible c F x ∧
        (∀ y : Weights F, Feasible c F y → objective w y ≤ objective w x) ∧
        objective w x ≤ (2:ℝ)^18 * OPT c F w ∧
        objective w x / (2:ℝ)^18 ≤ weight w (rounded c F w) := by
  exact theorem3

theorem fractional_coloring :
    ∀ c F, Valid c F → ∀ ω : ℕ, (∀ A, Clique c F A → A.card ≤ ω) →
      ∃ z : Labels → ℝ, (∀ A ∈ feasibleSets c F, 0 ≤ z A) ∧
        (∑ A ∈ feasibleSets c F, z A) ≤ (2:ℝ)^18 * ω ∧
        ∀ i ∈ F.ids, 1 ≤ ∑ A ∈ feasibleSets c F with i ∈ A, z A := by
  exact corollary33

end Article
