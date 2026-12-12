module

public import MWISR.ChargeCover

@[expose] public section

/-! Sum out the second portion and charge each unordered edge at most
once in each orientation. -/
noncomputable section
open Classical Finset
namespace MWISR.Charge
open ShareProof
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {c : Values}
variable {W w i j : ℕ} {e : Bool}
variable (ha : SharesOK G a) (hc : ∀ i ∈ s, 0 ≤ c i)

include ha in
lemma one_sign_le (hw : w ∈ scales L) (hj : j ∈ s) :
    a w j e ≤ ∑ f : Bool, a w j f :=
  single_le_sum (fun f _ => ha.nonneg w hw j hj f) (mem_univ e)

include ha hc in
lemma sum_per (hW : W ∈ scales L) (hi : i ∈ s) (hj : j ∈ s) :
    (∑ w ∈ scales L, per G a c W w i j e) ≤ cap G a c W i j e := by
  have h1 : (∑ w ∈ scales L, a w j e) ≤ m j := by
    rw [← ha.total j hj]
    exact sum_le_sum fun w hw => one_sign_le ha hw hj
  have h2 : (∑ w ∈ scales L with w < W, a w j e) ≤ below L a W j :=
    sum_le_sum fun w hw => one_sign_le ha (mem_filter.mp hw).1 hj
  have hx := ha.nonneg W hW i hi e
  have hu := outer_nn (G := G) (W := W) hc hi hj
  have hs := small_nn (j := j) (e := e) ha hW hi
  have hj' := hc j hj
  simp only [per, cap, sum_add_distrib]
  apply add_le_add
  · apply add_le_add
    · rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hu) (by positivity)
    · simp [hW]
  · rw [← sum_filter, ← sum_mul]
    simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hj') (by positivity)) hs

include ha hc in
lemma per_total (hi : i ∈ s) (hj : j ∈ s) :
    (∑ W ∈ scales L, ∑ w ∈ scales L, ∑ e : Bool, per G a c W w i j e) ≤ total G a c i j := by
  refine sum_le_sum fun W hW => ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ => sum_per ha hc hW hi hj

include ha hc in
lemma total_nn (hi : i ∈ s) (hj : j ∈ s) : 0 ≤ total G a c i j :=
  le_trans (sum_nonneg fun _ hW => sum_nonneg fun _ hw =>
    sum_nonneg fun _ _ => per_nn ha hc hW hw hi hj) (per_total ha hc hi hj)

include ha hc in
lemma edge_cost (hi : i ∈ s) (hj : j ∈ s) (hij : (R i).Meets (R j)) :
    (∑ t ∈ ticks L, min (c i) (c j) * (G.z a t i * G.z a t j)) ≤
      total G a c i j + total G a c j i := by
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (tick_pair G a ha i hi j hj)
    (le_min (hc i hi) (hc j hj))).trans ?_
  simp only [mul_sum]
  refine le_trans (sum_le_sum fun _ hW => sum_le_sum fun _ hw =>
    sum_le_sum fun e _ => covered (e := e) ha hc hW hw hi hj hij) ?_
  simp only [sum_add_distrib]
  apply add_le_add (per_total ha hc hi hj)
  rw [sum_comm]
  exact per_total ha hc hj hi

lemma ordered_sum (s : Family) (R : Rectangles) (f : ℕ → ℕ → ℝ)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i j) :
    (∑ ij ∈ edges s R, (f ij.1 ij.2 + f ij.2 ij.1)) ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
  simp only [edges, sum_filter, sum_product, sum_add_distrib]
  rw [sum_comm (s := s) (t := s) (f := fun i j =>
    if i < j ∧ (R i).Meets (R j) then f j i else 0)]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hf := hn i hi j hj
  split <;> split <;> linarith

include ha hc in
lemma loss_le_total :
    (∑ t ∈ ticks L, loss s R c (G.z a t)) ≤ ∑ i ∈ s, ∑ j ∈ s, total G a c i j := by
  simp only [loss]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun ij hij => ?_) (ordered_sum s R (total G a c)
    fun _ hi _ hj => total_nn ha hc hi hj)
  obtain ⟨hin,_,hm⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp hin
  exact edge_cost ha hc hi hj hm

end MWISR.Charge
