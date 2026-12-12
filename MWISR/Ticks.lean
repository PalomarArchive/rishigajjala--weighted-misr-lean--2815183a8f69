module

public import MWISR.TickSingle

@[expose] public section

/-!
For fixed portions the number of simultaneous ticks is the cardinality
of the intersection of two windows. It is at most the smaller scale.
-/
noncomputable section
open Classical Finset
namespace MWISR

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}

namespace TickProof
variable {G : GeoCert s R m L} {a : Shares} {W w i j : ℕ}

lemma count_intersection (u v : Finset ℕ) (r : Finset ℕ) (hu : u ⊆ r) (x y : ℝ) :
    (∑ h ∈ r, (if h ∈ u then x else 0) * (if h ∈ v then y else 0))
      = ((u ∩ v).card : ℝ) * (x * y) := by
  calc
    _ = ∑ h ∈ r, if h ∈ u ∩ v then x * y else 0 := by
      apply sum_congr rfl
      intro h _
      by_cases h₁ : h ∈ u <;> by_cases h₂ : h ∈ v <;> simp [h₁,h₂]
    _ = _ := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans hu)]
      rw [sum_const, nsmul_eq_mul]

lemma pair_window (ha : SharesOK G a) (hW : W ∈ scales L) (hw : w ∈ scales L)
    (hi : i ∈ s) (hj : j ∈ s) (e : Bool) :
    (∑ h ∈ range (8 * 4^L),
      (if h ∈ G.window W i e then a W i e / (W : ℝ) else 0) *
      (if h ∈ G.window w j e then a w j e / (w : ℝ) else 0)) ≤
      G.joint a W w i j e := by
  rw [count_intersection _ _ _ (inside G hW hi e), GeoCert.joint]
  have hW' := (scale_range hW).1
  have hw' := (scale_range hw).1
  have hn := mul_nonneg
    (div_nonneg (ha.nonneg W hW i hi e) (Nat.cast_nonneg (α := ℝ) W))
    (div_nonneg (ha.nonneg w hw j hj e) (Nat.cast_nonneg (α := ℝ) w))
  split
  · rcases le_total W w with h|h
    · rw [max_eq_right h]
      have hc : (G.window W i e ∩ G.window w j e).card ≤ W :=
        (card_le_card inter_subset_left).trans_eq (size G W i e)
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hn) ?_
      exact le_of_eq (by field_simp)
    · rw [max_eq_left h]
      have hc : (G.window W i e ∩ G.window w j e).card ≤ w :=
        (card_le_card inter_subset_right).trans_eq (size G w j e)
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hn) ?_
      exact le_of_eq (by field_simp)
  · rename_i hempty
    simp [not_nonempty_iff_eq_empty.mp hempty]

lemma reorder (L : ℕ) (f : Bool → ℕ → ℕ → ℕ → ℝ) :
    (∑ e : Bool, ∑ h ∈ range (8 * 4^L), ∑ W ∈ scales L, ∑ w ∈ scales L, f e h W w)
      = ∑ W ∈ scales L, ∑ w ∈ scales L, ∑ e : Bool, ∑ h ∈ range (8 * 4^L), f e h W w := by
  calc
    _ = ∑ e : Bool, ∑ W ∈ scales L, ∑ w ∈ scales L,
        ∑ h ∈ range (8 * 4^L), f e h W w := by
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

end TickProof

theorem tick_pair (G : GeoCert s R m L) (a : Shares) (ha : SharesOK G a)
    (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
    (∑ t ∈ ticks L, G.z a t i * G.z a t j)
      ≤ ∑ W ∈ scales L, ∑ w ∈ scales L, ∑ e : Bool, G.joint a W w i j e := by
  let f (e : Bool) (h W w : ℕ) : ℝ :=
    (if h ∈ G.window W i e then a W i e / (W : ℝ) else 0) *
    (if h ∈ G.window w j e then a w j e / (w : ℝ) else 0)
  calc
    _ = ∑ e : Bool, ∑ h ∈ range (8 * 4^L), ∑ W ∈ scales L, ∑ w ∈ scales L,
        f e h W w := by
      rw [ticks, sum_product]
      refine sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
      rw [GeoCert.z, GeoCert.z, sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = _ := TickProof.reorder L f
    _ ≤ _ := sum_le_sum fun _ hW => sum_le_sum fun _ hw => sum_le_sum fun e _ =>
      TickProof.pair_window ha hW hw hi hj e

end MWISR
