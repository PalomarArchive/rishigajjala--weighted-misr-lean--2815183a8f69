module

public import MWISR.ChargePair

@[expose] public section

/-! Classify pairs by scale and orientation. At equal scales a corner
owner can be chosen first. If neither direction has a corner, choose the
direction of crossing according to the common sign of the portions. -/
noncomputable section
open Classical Finset
namespace MWISR.Charge
open ShareProof
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {c : Values}
variable {W w i j : ℕ} {e : Bool}
variable (ha : SharesOK G a) (hc : ∀ i ∈ s, 0 ≤ c i)

lemma joint_symm (G : GeoCert s R m L) (a : Shares) (W w i j : ℕ) (e : Bool) :
    G.joint a W w i j e = G.joint a w W j i e := by
  unfold GeoCert.joint
  rw [inter_comm, max_comm, mul_comm]

include ha hc in
lemma equal_oriented (hW : W ∈ scales L) (hi : i ∈ s) (hj : j ∈ s)
    (hw : (G.window W i e ∩ G.window W j e).Nonempty)
    (hr : G.removal j ≤ W) (ho : boundary G i j ∨ (R i).Cross (R j) e) :
    min (c i) (c j) * (a W i e * a W j e / (W : ℝ)) ≤ per G a c W W i j e := by
  by_cases hb : boundary G i j
  · exact outer_paid ha hc hW hW hi hj (near_of_overlap hi hj le_rfl hr hw) (Or.inl hb)
  have hcr := ho.resolve_left hb
  refine same_paid ha hc hW hi hj
    ⟨allowed_of_arrow (Box.arrow_of_cross hcr) hb, cross_pos hi hj hcr, ?_⟩
  obtain ⟨t,ht⟩ := hw
  simp only [GeoCert.window, mem_inter, mem_Ico] at ht
  omega

include ha hc in
lemma unequal_oriented (hW : W ∈ scales L) (hw : w ∈ scales L)
    (hi : i ∈ s) (hj : j ∈ s) (hij : (R i).Meets (R j)) (hl : w < W)
    (hr : G.removal j ≤ w) (ht : (G.window W i e ∩ G.window w j e).Nonempty) :
    min (c i) (c j) * (a W i e * a w j e / (W : ℝ)) ≤ per G a c W w i j e := by
  by_cases hp : boundary G i j ∨ (R j).Inside (R i)
  · exact outer_paid ha hc hW hw hi hj (near_of_overlap hi hj hl.le hr ht) hp
  push Not at hp
  obtain ⟨d,hd⟩ := Box.arrow_of_meets hij (fun h => hp.1 (.inl h)) hp.2
  exact small_paid ha hc hW hw hi hj hl
    (d := d) ⟨allowed_of_arrow hd hp.1, tick_separation G hW hw hl ht⟩

include ha hc in
lemma oriented (hW : W ∈ scales L) (hw : w ∈ scales L)
    (hi : i ∈ s) (hj : j ∈ s) (hij : (R i).Meets (R j)) (hl : w ≤ W) :
    min (c i) (c j) * G.joint a W w i j e ≤ per G a c W w i j e + per G a c w W j i e := by
  have hu := per_nn (e := e) ha hc hW hw hi hj
  have hv := per_nn (e := e) ha hc hw hW hj hi
  have hnn := add_nonneg hu hv
  unfold GeoCert.joint
  rw [max_eq_left hl]
  split
  case isFalse => rwa [mul_zero]
  case isTrue ht =>
    by_cases hr : G.removal j ≤ w
    case neg =>
      rw [ha.vanish w hw j hj (not_le.mp hr) e, mul_zero, zero_div, mul_zero]
      exact hnn
    rcases hl.eq_or_lt with heq|hlt
    · subst w
      by_cases hs : G.removal i ≤ W
      case neg =>
        rw [ha.vanish W hW i hi (not_le.mp hs) e, zero_mul, zero_div, mul_zero]
        exact hnn
      have hor : (boundary G i j ∨ (R i).Cross (R j) e) ∨
          (boundary G j i ∨ (R j).Cross (R i) e) := by
        by_cases hb : (R i).corner (R j)
        · exact .inl (.inl (.inl hb))
        by_cases hb' : (R j).corner (R i)
        · exact .inr (.inl (.inl hb'))
        exact (Box.cross_of_meets hij hb hb' e).imp Or.inr Or.inr
      rcases hor with hor|hor
      · exact le_add_of_le_of_nonneg (equal_oriented ha hc hW hi hj ht hr hor) hv
      · rw [min_comm, mul_comm (a W i e)]
        rw [inter_comm] at ht
        exact le_add_of_nonneg_of_le hu (equal_oriented ha hc hW hj hi ht hs hor)
    · exact le_add_of_le_of_nonneg (unequal_oriented ha hc hW hw hi hj hij hlt hr ht) hv

include ha hc in
lemma covered (hW : W ∈ scales L) (hw : w ∈ scales L)
    (hi : i ∈ s) (hj : j ∈ s) (hij : (R i).Meets (R j)) :
    min (c i) (c j) * G.joint a W w i j e ≤ per G a c W w i j e + per G a c w W j i e := by
  rcases le_total w W with hl|hl
  · exact oriented ha hc hW hw hi hj hij hl
  · rw [joint_symm, min_comm, add_comm]
    obtain ⟨p,hpi,hpj⟩ := hij
    exact oriented ha hc hw hW hj hi ⟨p,hpj,hpi⟩ hl

end MWISR.Charge
