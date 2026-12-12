module

public import MWISR.ShareStages

@[expose] public section

/-!
Every strictly smaller scale than 4w is at most w. Hence the mass below
4w is exactly the reserve from which the shares at w were assigned. The
row at w pays for 4w, and the scale 1 has no bill to pay below it.
-/
noncomputable section
open Classical Finset
namespace MWISR
namespace ShareProof

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {w v i : ℕ}

lemma consecutive (hw : w ∈ scales L) (hv : v ∈ scales L) :
    v < 4*w ↔ v ≤ w := by
  have hpos := scale_pos hw
  obtain ⟨x, _, rfl⟩ := mem_image.mp hw
  obtain ⟨y, _, rfl⟩ := mem_image.mp hv
  constructor
  · intro h
    by_cases hxy : y ≤ x
    · exact Nat.pow_le_pow_right (by decide) hxy
    · have h' := Nat.pow_le_pow_right (n := 4) (by decide)
        (show x+1 ≤ y by omega)
      rw [pow_succ, mul_comm] at h'
      omega
  · omega

lemma parent_image :
    (scales L).erase 1 ⊆ (scales L).image (fun w => 4*w) := by
  intro v hv
  obtain ⟨h1,hv⟩ := mem_erase.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  cases k with
  | zero => exact False.elim (h1 (by simp))
  | succ k =>
    refine mem_image.mpr ⟨4^k, mem_image.mpr ⟨k,?_,rfl⟩, ?_⟩
    · simp only [mem_range] at hk ⊢
      omega
    · rw [pow_succ, mul_comm]

lemma below_one (a : Shares) (L i : ℕ) : below L a 1 i = 0 := by
  refine sum_eq_zero fun v hv => ?_
  obtain ⟨h,hv⟩ := mem_filter.mp hv
  have hp := scale_pos h
  omega

lemma below_reserve (P : Stage G a (scales L)) (hw : w ∈ scales L) (hi : i ∈ s) :
    below L a (4*w) i = reserve a (scales L) m w i := by
  have hf : ((scales L).filter fun v => v < 4*w) =
      ((scales L).filter fun v => ¬ w < v) := by
    ext v
    simp only [mem_filter]
    by_cases hv : v ∈ scales L
    · simp [hv, consecutive hw hv]
    · simp [hv]
  unfold below reserve
  rw [hf, ← P.full i hi (G.removal_mem i hi)]
  unfold used
  rw [eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not (scales L) (fun v => w < v)
    (fun v => ∑ e : Bool, a v i e)

def payment (G : GeoCert s R m L) (a : Shares) (i W : ℕ) : ℝ :=
  below L a W i * (∑ d : Bool, G.bill a W d i) / (W : ℝ)

lemma payment_nn (P : Stage G a (scales L)) (hi : i ∈ s) (W : ℕ) :
    0 ≤ payment G a i W := by
  have hb : 0 ≤ below L a W i :=
    sum_nonneg fun v _ => sum_nonneg fun e _ => (P.prior v).nn i hi e
  exact div_nonneg (mul_nonneg hb
    (sum_nonneg fun d _ => (P.prior W).nonneg d i)) (by positivity)

lemma paid_parent (P : Stage G a (scales L)) (hi : i ∈ s) (hw : w ∈ scales L) :
    payment G a i (4*w) ≤ 1024 * (∑ e : Bool, a w i e) := by
  unfold payment
  by_cases h : G.removal i ≤ w
  · rw [below_reserve P hw hi]
    exact (P.ready w hw).charge i hi h
  · have hb : below L a (4*w) i = 0 := by
      refine sum_eq_zero fun v hv => ?_
      obtain ⟨hv, hlt⟩ := mem_filter.mp hv
      have hv' := (consecutive hw hv).mp hlt
      exact sum_eq_zero fun e _ => (P.ready v hv).zero i hi (by omega) e
    simp [hb, (P.ready w hw).zero i hi (lt_of_not_ge h)]

lemma payment_total (P : Stage G a (scales L)) (hi : i ∈ s) :
    (∑ W ∈ scales L, payment G a i W) ≤ 1024 * (m i : ℝ) := by
  have h1 : 1 ∈ scales L := mem_image.mpr ⟨0, by simp, by simp⟩
  calc
    _ = ∑ W ∈ (scales L).erase 1, payment G a i W := by
      have h := sum_erase_add (scales L) (payment G a i) h1
      have hz : payment G a i 1 = 0 := by simp [payment, below_one]
      rw [hz, add_zero] at h
      exact h.symm
    _ ≤ ∑ W ∈ (scales L).image (fun w => 4*w), payment G a i W :=
      sum_le_sum_of_subset_of_nonneg parent_image fun W _ _ => payment_nn P hi W
    _ = ∑ w ∈ scales L, payment G a i (4*w) :=
      sum_image (fun _ _ _ _ he => Nat.mul_left_cancel (by decide : 0 < 4) he)
    _ ≤ ∑ w ∈ scales L, 1024 * (∑ e : Bool, a w i e) :=
      sum_le_sum fun _ hw => paid_parent P hi hw
    _ = _ := by
      rw [← mul_sum, ← P.full i hi (G.removal_mem i hi)]
      rfl

end ShareProof

theorem shares_exist {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
    (G : GeoCert s R m L) : ∃ a : Shares, SharesOK G a := by
  obtain ⟨a, P⟩ := ShareProof.construct G (scales L) (Finset.Subset.refl _)
  exact ⟨a, fun w hw => (P.ready w hw).prior.nn,
    fun w hw => (P.ready w hw).zero, fun i hi => P.full i hi (G.removal_mem i hi),
    fun w hw => (P.ready w hw).prior.bound, fun _ hi => ShareProof.payment_total P hi⟩

end MWISR
