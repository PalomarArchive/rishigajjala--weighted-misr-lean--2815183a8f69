module

public import MWISR.ChargeDefs

@[expose] public section

/-! A single overlapping pair is paid for in at least one orientation. -/
noncomputable section
open Classical Finset
namespace MWISR.Charge
open ShareProof
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {c : Values}
variable {W w i j : ℕ} {e : Bool}
variable (ha : SharesOK G a) (hc : ∀ i ∈ s, 0 ≤ c i)

lemma cross_pos (hi : i ∈ s) (hj : j ∈ s) (h : (R i).Cross (R j) e) :
    G.pos e i < G.pos e j := by
  cases e
  · have h₁ := G.label_lt i hi
    have h₂ := G.inc j hj i hi ⟨h.2,h.1⟩
    simp only [GeoCert.pos, Bool.false_eq_true, ite_false]
    omega
  · exact G.inc i hi j hj h

lemma allowed_of_arrow {d : Bool} (h : (R i).Arrow (R j) d) (hb : ¬ boundary G i j) :
    G.allowed W d i j := by
  refine ⟨h, ?_⟩
  rintro rfl _ hy
  exact hb (Or.inr ⟨h.2,hy⟩)

lemma near_of_overlap (hi : i ∈ s) (hj : j ∈ s) (hl : w ≤ W) (hr : G.removal j ≤ w)
    (h : (G.window W i e ∩ G.window w j e).Nonempty) : Window G W i j := by
  obtain ⟨x,hx⟩ := h
  simp only [mem_inter, GeoCert.window, mem_Ico] at hx
  have li := G.label_lt i hi
  have lj := G.label_lt j hj
  unfold Window
  cases e <;> simp [GeoCert.pos] at hx <;> omega

include ha hc in
lemma outer_paid (hW : W ∈ scales L) (hw : w ∈ scales L) (hi : i ∈ s) (hj : j ∈ s)
    (h : Window G W i j) (ho : boundary G i j ∨ (R j).Inside (R i)) :
    min (c i) (c j) * (a W i e * a w j e / (W : ℝ)) ≤ per G a c W w i j e := by
  obtain ⟨_,v,t⟩ := per_parts (e := e) ha hc hW hw hi hj
  have hv : min (c i) (c j) ≤ outer G c W i j := by
    have ci := hc i hi
    have cj := hc j hj
    unfold outer
    rcases ho with hb | hb
    · rw [ite_eq_left ⟨h,hb⟩]
      exact le_add_of_le_of_nonneg (min_le_left _ _) (by split <;> positivity)
    · rw [ite_eq_left (show Window G W i j ∧ (R j).Inside (R i) from ⟨h,hb⟩)]
      exact le_add_of_nonneg_of_le (by split <;> positivity) (min_le_right _ _)
  have hi' := ha.nonneg W hW i hi e
  have hj' := ha.nonneg w hw j hj e
  unfold per
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ v) t
  refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ a W i e * a w j e / (W : ℝ))).trans_eq ?_
  ring

include ha hc in
lemma same_paid (hW : W ∈ scales L) (hi : i ∈ s) (hj : j ∈ s)
    (h : G.wide W e i j e) :
    min (c i) (c j) * (a W i e * a W j e / (W : ℝ)) ≤ per G a c W W i j e := by
  obtain ⟨u,_,t⟩ := per_parts (e := e) ha hc hW hW hi hj
  have hi' := ha.nonneg W hW i hi e
  have hj' := ha.nonneg W hW j hj e
  unfold per
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le u ?_) t
  rw [ite_eq_left rfl, same, ite_eq_left h]
  refine (mul_le_mul_of_nonneg_right (min_le_right (c i) (c j))
    (by positivity : 0 ≤ a W i e * a W j e / (W : ℝ))).trans_eq ?_
  ring

include ha hc in
lemma small_paid (hW : W ∈ scales L) (hw : w ∈ scales L) (hi : i ∈ s) (hj : j ∈ s)
    (hl : w < W) {d : Bool} (h : G.narrow W d i j e) :
    min (c i) (c j) * (a W i e * a w j e / (W : ℝ)) ≤ per G a c W w i j e := by
  obtain ⟨u,v,_⟩ := per_parts (e := e) ha hc hW hw hi hj
  have hi' := ha.nonneg W hW i hi e
  have hj' := ha.nonneg w hw j hj e
  have cj := hc j hj
  have hs : a W i e ≤ small G a W i j e := by
    unfold small
    have hn : ∀ k ∈ (univ : Finset Bool), 0 ≤ if G.narrow W k i j e then a W i e else 0 := by
      intro k _
      split <;> positivity
    simpa only [ite_eq_left h] using single_le_sum
      (f := fun k => if G.narrow W k i j e then a W i e else 0) hn (mem_univ d)
  unfold per
  refine le_add_of_nonneg_of_le (add_nonneg u v) ?_
  rw [ite_eq_left hl]
  refine (mul_le_mul_of_nonneg_right (min_le_right (c i) (c j))
    (by positivity : 0 ≤ a W i e * a w j e / (W : ℝ))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ c j * a w j e / (W : ℝ)))
  exact le_of_eq (by ring)

end MWISR.Charge
