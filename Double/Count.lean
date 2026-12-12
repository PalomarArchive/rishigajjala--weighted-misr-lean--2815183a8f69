module

public import Double.Challenge
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ByContra

@[expose] public section

/-! Finite weighted counts and transfer of charges. -/
noncomputable section
open Classical Finset
namespace CutCount

variable {α β : Type} {I E : Finset α} {T : Finset β} {w : α → ℝ}
  {P Q : α → Prop} {u v b : ℝ}

/-- An upper bound for every subfamily satisfying a predicate. -/
def Pays (E : Finset α) (w : α → ℝ) (P : α → Prop) (u : ℝ) : Prop :=
  ∀ I ⊆ E, (∀ i ∈ I, P i) → (∑ i ∈ I, w i) ≤ u

lemma Pays.either (a : Pays E w P u) (b' : Pays E w Q v) :
    Pays E w (fun i => P i ∨ Q i) (u + v) := by
  intro I hI h
  rw [← sum_filter_add_sum_filter_not I P w]
  refine add_le_add (a _ ((filter_subset _ _).trans hI) ?_)
    (b' _ ((filter_subset _ _).trans hI) ?_)
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro i hi
    obtain ⟨ii, hn⟩ := mem_filter.mp hi
    exact (h i ii).resolve_left hn

lemma sum_by_card (cap : ∀ i ∈ I, w i ≤ u) (hu : 0 ≤ u)
    (cnt : (I.card : ℝ) ≤ b) : (∑ i ∈ I, w i) ≤ b * u := by
  calc
    _ ≤ ∑ _i ∈ I, u := sum_le_sum cap
    _ = (I.card : ℝ) * u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right cnt hu

lemma turn_sum (I : Finset α) (T : Finset β) (R : α → β → Prop) (a : α → β → ℝ) :
    (∑ i ∈ I, ∑ j ∈ T with R i j, a i j) =
      ∑ j ∈ T, ∑ i ∈ I with R i j, a i j := by
  simp_rw [sum_filter]
  exact sum_comm

lemma group_sum (R : α → β → Prop) {cost : β → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hit : ∀ i ∈ I, ∃ j ∈ T, R i j)
    (piece : ∀ j ∈ T, (∑ i ∈ I with R i j, w i) ≤ cost j) :
    (∑ i ∈ I, w i) ≤ ∑ j ∈ T, cost j := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ T with R i j, w i := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨j, hj, h⟩ := hit i hi
      exact single_le_sum (f := fun _ => w i) (fun _ _ => hw i hi)
        (mem_filter.mpr ⟨hj, h⟩)
    _ = ∑ j ∈ T, ∑ i ∈ I with R i j, w i := turn_sum _ _ _ (fun i _ => w i)
    _ ≤ _ := sum_le_sum piece

lemma group_flat (R : α → β → Prop)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hit : ∀ i ∈ I, ∃ j ∈ T, R i j)
    (cnt : (T.card : ℝ) ≤ b) (hu : 0 ≤ u)
    (piece : ∀ j ∈ T, (∑ i ∈ I with R i j, w i) ≤ u) :
    (∑ i ∈ I, w i) ≤ b * u := by
  refine (group_sum (cost := fun _ => u) R hw hit piece).trans ?_
  simpa using (mul_le_mul_of_nonneg_right cnt hu)

lemma group_card (R : α → β → Prop)
    (hit : ∀ i ∈ I, ∃ j ∈ T, R i j)
    (cnt : (T.card : ℝ) ≤ b) (hu : 0 ≤ u)
    (piece : ∀ j ∈ T, ((I.filter (fun i => R i j)).card : ℝ) ≤ u) :
    (I.card : ℝ) ≤ b * u := by
  simpa using group_flat (w := fun _ => 1) R (by simp) hit cnt hu
    (fun j hj => by simpa using piece j hj)

lemma set_union_card [DecidableEq α] (S T : Finset α) :
    ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) := by
  exact_mod_cast card_union_le S T

lemma fit_card {J : Finset α} (h : I ⊆ J) : (I.card : ℝ) ≤ J.card := by
  exact_mod_cast card_le_card h

lemma Packing.positive {S : Scene} (h : Packing S) {i : ℕ} (hi : i ∈ S.events) :
    0 ≤ S.w i := h.nonneg _ (h.sub hi)

lemma Packing.turn {S : Scene} (h : Packing S) : Packing S.turn where
  nonneg := h.nonneg
  sub := h.sub
  point := fun i hi => ⟨(h.point i hi).2, (h.point i hi).1⟩
  unique := fun i hi j hj x y a b =>
    h.unique i hi j hj y x ⟨a.2,a.1⟩ ⟨b.2,b.1⟩

/-- One rectangle per pair of line coordinates. -/
lemma grid_bound {S : Scene} (h : Packing S) {J : Finset ℕ}
    (subJ : J ⊆ S.events) {X Y : Finset ℝ} {nx ny : ℝ}
    (hx : (X.card : ℝ) ≤ nx) (hy : (Y.card : ℝ) ≤ ny)
    (hit : ∀ i ∈ J, S.x i ∈ X ∧ S.y i ∈ Y) :
    (J.card : ℝ) ≤ nx * ny := by
  have H : J.card ≤ (X ×ˢ Y).card := by
    refine card_le_card_of_injOn (fun i => (S.x i, S.y i))
      (fun i hi => mem_product.mpr (hit i hi)) ?_
    intro i hi j hj eq
    have e : (S.x i, S.y i) = (S.x j, S.y j) := eq
    have he := Prod.mk.inj e
    apply h.unique _ (h.sub (subJ hi)) _ (h.sub (subJ hj)) _ _ (h.point _ (subJ hi))
    rw [he.1, he.2]
    exact h.point _ (subJ hj)
  rw [card_product] at H
  have h₁ : (J.card : ℝ) ≤ X.card * (Y.card : ℝ) := by exact_mod_cast H
  exact h₁.trans (mul_le_mul hx hy (by positivity) ((by positivity : (0:ℝ) ≤ X.card).trans hx))

structure Side where
  boxes : Finset HSupport
  owner : ℕ → HSupport

abbrev Tested (L : ℝ) (S : Scene) := Profile L S.family S.rect S.w

structure Ready (L : ℝ) (S : Scene) (A : Side) : Prop extends
    Scheme L S.family S.rect S.w A.boxes where
  valid : ∀ i ∈ S.events, A.owner i ∈ A.boxes
  hit_line : ∀ i ∈ S.events, S.y i ∈ (A.owner i).lines
  event_fit : ∀ i ∈ S.events, (S.rect i).within (A.owner i).box
  event_cap : ∀ i ∈ S.events, S.w i ≤ (A.owner i).cap

end CutCount
