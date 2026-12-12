module

public import MWISR.TickDefs

@[expose] public section

/-! Each eligible window comprises precisely W ticks. The windows on one
rectangle are disjoint, and two different scales imply a signed label gap. -/
noncomputable section
open Classical Finset
namespace MWISR
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}

namespace TickProof
variable {G : GeoCert s R m L} {a : Shares} {W w i : ℕ} {e : Bool}

lemma scale_range (h : W ∈ scales L) : 0 < W ∧ W ≤ 4^L := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact ⟨by positivity, Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hk))⟩

lemma separation (hW : W ∈ scales L) (hw : w ∈ scales L) (hlt : w < W) :
    4*w ≤ W := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hW
  obtain ⟨l,_,rfl⟩ := mem_image.mp hw
  have hlk : l < k := lt_of_not_ge fun h => hlt.not_ge (Nat.pow_le_pow_right (by decide) h)
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hlk

lemma size (G : GeoCert s R m L) (W i : ℕ) (e : Bool) :
    (G.window W i e).card = W := by
  rw [GeoCert.window, Nat.card_Ico]
  omega

lemma inside (G : GeoCert s R m L) (hW : W ∈ scales L) (hi : i ∈ s) (e : Bool) :
    G.window W i e ⊆ range (8 * 4^L) := by
  intro h hh
  have hp : G.pos e i ≤ 4^L := by
    have hlabel := G.label_lt i hi
    cases e <;> simp [GeoCert.pos] <;> omega
  have hu := (scale_range hW).2
  have hh' := (mem_Ico.mp hh).2
  exact mem_range.mpr (by omega)

lemma one_window (G : GeoCert s R m L) (a : Shares) (hW : W ∈ scales L)
    (hi : i ∈ s) (e : Bool) :
    (∑ h ∈ range (8 * 4^L), if h ∈ G.window W i e then a W i e / (W : ℝ) else 0)
      = a W i e := by
  have hpos := (scale_range hW).1
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (inside G hW hi e)]
  rw [sum_const, size, nsmul_eq_mul]
  field_simp

lemma share_bound (ha : SharesOK G a) (hW : W ∈ scales L) (hi : i ∈ s) (e : Bool) :
    a W i e / (W : ℝ) ≤ 64 := by
  have hpos := (scale_range hW).1
  by_cases hr : G.removal i ≤ W
  · let p : Point := ((R i).X.lo, (R i).Y.lo)
    have hp : (R i).Hit p := ⟨⟨le_rfl, (R i).X.good⟩, ⟨le_rfl, (R i).Y.good⟩⟩
    have hd := G.depth W hW (G.label i) p
    have hm : m i ≤ 64 * W := by
      refine le_trans (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ?_) hd
      exact mem_filter.mpr ⟨hi,hr,le_rfl,Nat.le_add_right _ _,hp⟩
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ d : Bool, a W i d :=
        single_le_sum (fun d _ => ha.nonneg W hW i hi d) (mem_univ e)
      _ ≤ ∑ v ∈ scales L, ∑ d : Bool, a v i d :=
        single_le_sum (fun v hv => sum_nonneg fun d _ => ha.nonneg v hv i hi d) hW
      _ = (m i : ℝ) := ha.total i hi
      _ ≤ _ := by exact_mod_cast hm
  · simp [ha.vanish W hW i hi (lt_of_not_ge hr)]

end TickProof

theorem tick_separation (G : GeoCert s R m L) {W w i j : ℕ} {e : Bool}
    (hW : W ∈ scales L) (hw : w ∈ scales L) (hlt : w < W)
    (h : (G.window W i e ∩ G.window w j e).Nonempty) :
    4 * G.pos e i + W < 4 * G.pos e j ∧
    4 * G.pos e j < 4 * G.pos e i + 3 * W := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
  have h₃ := TickProof.separation hW hw hlt
  simp only [GeoCert.window, mem_Ico] at h₁ h₂
  omega

theorem tick_gain (G : GeoCert s R m L) (a : Shares) (ha : SharesOK G a)
    (i : ℕ) (hi : i ∈ s) : (∑ t ∈ ticks L, G.z a t i) = (m i : ℝ) := by
  rw [ticks, sum_product, ← ha.total i hi, sum_comm (s := scales L)]
  refine sum_congr rfl fun e _ => ?_
  simp only [GeoCert.z]
  rw [sum_comm]
  exact sum_congr rfl fun _ hW => TickProof.one_window G a hW hi e

theorem tick_range (G : GeoCert s R m L) (a : Shares) (ha : SharesOK G a)
    (i : ℕ) (hi : i ∈ s) (t : Bool × ℕ) :
    0 ≤ G.z a t i ∧ G.z a t i ≤ 64 := by
  constructor
  · refine sum_nonneg fun W hW => ?_
    split
    · exact div_nonneg (ha.nonneg W hW i hi _) (by positivity)
    · exact le_rfl
  · by_cases h : ∃ W ∈ scales L, t.2 ∈ G.window W i t.1
    · obtain ⟨W, hW, ht⟩ := h
      have uniq : ∀ w ∈ scales L, w ≠ W → t.2 ∉ G.window w i t.1 := by
        intro w hw hne ht'
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · have hgap := (tick_separation G hW hw hlt
            ⟨t.2, mem_inter.mpr ⟨ht,ht'⟩⟩).1
          omega
        · have hgap := (tick_separation G hw hW hlt
            ⟨t.2, mem_inter.mpr ⟨ht',ht⟩⟩).1
          omega
      rw [GeoCert.z, sum_eq_single_of_mem W hW (fun w hw hne => ite_eq_right (uniq w hw hne)),
        ite_eq_left ht]
      exact TickProof.share_bound ha hW hi t.1
    · push Not at h
      have hz : G.z a t i = 0 := sum_eq_zero fun W hW => ite_eq_right (h W hW)
      rw [hz]
      norm_num

end MWISR
