module

public import Separator.Sample

@[expose] public section

/-!
# The cost of a collection of selected faces

Use two nets. One controls the count of rectangles meeting a nonsampled
face and the other controls their total weight. An actual sample face
contains its own label and cannot meet any other comparison label.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short.Sample

variable {gx gy : Finset ℝ} {Q T : Box} {O S P : Ids} {R : Rect}
  {w : ℕ → ℝ} {F D : Finset Box} {N q h : ℕ}

/-- The sample only needs to certify boxes that miss it. -/
structure Nets (gx gy : Finset ℝ) (R : Rect) (O S : Ids) (w : ℕ → ℝ) (N : ℕ) : Prop where
  sub : S ⊆ O
  count : ∀ T, OnGrid gx gy T → misses S R T → N * (hits O R T).card ≤ O.card
  cost : ∀ T, OnGrid gx gy T → misses S R T →
    (N : ℝ) * (∑ i ∈ hits O R T, w i) ≤ ∑ i ∈ O, w i

theorem two_nets (Q : Box) (R : Rect) (hw : ∀ i ∈ O, 0 ≤ w i)
    (grid : gx.card^2 * gy.card^2 ≤ 2^h) (pos : 0 < N) :
    ∃ S, S.card ≤ 2*N*(h+1) ∧ Nets gx gy R O S w N := by
  obtain ⟨A,ha,sa,na⟩ := net Q R (w := fun _ => 1)
    (O := O) (fun _ _ => zero_le_one) grid pos
  obtain ⟨B,hb,sb,nb⟩ := net Q R hw grid pos
  refine ⟨A ∪ B,?_,union_subset ha hb,?_,?_⟩
  · rw [mul_assoc, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add sa sb)
  · intro T ht no
    have h := na T ht (fun i hi => no i (mem_union_left B hi))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  exact fun T ht no => nb T ht (fun i hi => no i (mem_union_right A hi))

def Cut (R : Rect) (T : Box) (i : ℕ) := (R i).meets T ∧ ¬ (R i).within T
def bill (O : Ids) (R : Rect) (w : ℕ → ℝ) (T : Box) :=
  ∑ i ∈ O with Cut R T i, w i

theorem Nets.bounds (nets : Nets gx gy R O S w N)
    (tiles : Sweep.Tiling gx gy Q (S.image R) (P.image R) F)
    (nonneg : ∀ i ∈ O, 0 ≤ w i) (many : 2 ≤ O.card) (large : 2 ≤ N)
    (pack : ∀ i ∈ O, ∀ j ∈ O, (R i).meets (R j) → i = j)
    (ht : T ∈ F) :
    2 * (hits O R T).card ≤ O.card ∧ (N : ℝ) * bill O R w T ≤ ∑ i ∈ O, w i := by
  by_cases sample : T ∈ S.image R
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp sample
    have few : hits O R (R i) ⊆ {i} := by
      intro j hj
      obtain ⟨hj',hit⟩ := mem_filter.mp hj
      exact mem_singleton.mpr (pack j hj' i (nets.sub hi) hit)
    have none : O.filter (Cut R (R i)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj',hit,no⟩ := mem_filter.mp hj
      have eq := pack j hj' i (nets.sub hi) hit
      exact no (by rw [eq]; exact brefl _)
    constructor
    · have h := card_le_card few
      rw [card_singleton] at h
      omega
    rw [bill,none,sum_empty,mul_zero]
    exact sum_nonneg nonneg
  have no : misses S R T := by
    intro i hi e
    have hsi := mem_image_of_mem R hi
    exact sample ((tiles.pieces.apart _ (tiles.sampled hsi) _ ht e) ▸ hsi)
  have sub : O.filter (Cut R T) ⊆ hits O R T := by
    intro i hi
    obtain ⟨hi',m,_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',m⟩
  refine ⟨(Nat.mul_le_mul_right _ large).trans (nets.count T (tiles.grid T ht) no),?_⟩
  apply le_trans _ (nets.cost T (tiles.grid T ht) no)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => nonneg i (mem_filter.mp hi).1)) (Nat.cast_nonneg _)

theorem intact (tiles : Sweep.Tiling gx gy Q (S.image R) (P.image R) F)
    (sub : D ⊆ F) : ∀ i ∈ P, Survives D (R i) := by
  intro i hi T ht meet
  obtain ⟨U,hu,fit⟩ := tiles.protectedFit _ (mem_image_of_mem _ hi)
  have h := tiles.pieces.apart _ hu _ (sub ht) (meetUp fit (brefl _) meet)
  exact h ▸ fit

private theorem sum_bills (nonneg : ∀ i ∈ O, 0 ≤ w i) (R : Rect) (D : Finset Box) :
    (∑ i ∈ O with ¬Survives D (R i), w i) ≤ ∑ T ∈ D, bill O R w T := by
  unfold bill
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  have nn : ∀ T ∈ D, (0 : ℝ) ≤ if Cut R T i then w i else 0 := by
    intro T _
    split <;> [exact nonneg i hi; exact le_rfl]
  split
  · rename_i no
    unfold Survives at no
    push Not at no
    obtain ⟨T,ht,m,h⟩ := no
    have e : Cut R T i := ⟨m,h⟩
    simpa only [ite_eq_left e] using single_le_sum nn ht
  exact sum_nonneg nn

theorem cheap (nonneg : ∀ i ∈ O, 0 ≤ w i)
    (bills : ∀ T ∈ D, (N : ℝ) * bill O R w T ≤ ∑ i ∈ O, w i)
    (positive : 0 < N) (few : q*D.card ≤ N) :
    (q : ℝ) * (∑ i ∈ O with ¬Survives D (R i), w i) ≤ ∑ i ∈ O, w i := by
  have pay : (N : ℝ) * (∑ i ∈ O with ¬Survives D (R i), w i) ≤
      D.card * ∑ i ∈ O, w i := by
    apply le_trans (mul_le_mul_of_nonneg_left (sum_bills nonneg R D) (Nat.cast_nonneg _))
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bills
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr positive)
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg _))
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (sum_nonneg nonneg)

end Short.Sample
