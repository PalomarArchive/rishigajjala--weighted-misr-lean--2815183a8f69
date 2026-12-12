module

public import MWISR.ChargeOuter

@[expose] public section

/-! Sum the four charges over all scales. -/
noncomputable section
open Classical Finset
namespace MWISR.Charge
open ShareProof
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {c : Values}
variable {W w i j : ℕ} {e : Bool}
variable (ha : SharesOK G a) (hc : ∀ i ∈ s, 0 ≤ c i)

include ha hc in
lemma outer_total (hn : Nested s R m c) (hi : i ∈ s) :
    (∑ j ∈ s, ∑ W ∈ scales L, ∑ e : Bool, a W i e / W * (outer G c W i j * m j)) ≤
      448 * ((m i : ℝ) * c i) := by
  rw [sum_comm, ← ha.total i hi, sum_mul, mul_sum]
  refine sum_le_sum fun W hW => ?_
  have hw : 0 < (W : ℝ) := by exact_mod_cast scale_pos hW
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum]
  have h := ha.nonneg W hW i hi e
  refine (mul_le_mul_of_nonneg_left (outer_bound hc G hn hW hi)
    (by positivity : 0 ≤ a W i e / (W : ℝ))).trans_eq ?_
  field_simp

include ha in
lemma same_load (hW : W ∈ scales L) (j : ℕ) (e : Bool) :
    (∑ i ∈ s, same G a W i j e) ≤ G.load a W e j := by
  refine sum_le_sum fun i hi => ?_
  unfold same
  apply single_le_sum (f := fun d => if G.wide W e i j d then a W i d else 0) _ (mem_univ e)
  intro f _
  split
  · exact ha.nonneg W hW i hi f
  · exact le_rfl

include ha hc in
lemma same_total (hj : j ∈ s) :
    (∑ i ∈ s, ∑ W ∈ scales L, ∑ e : Bool, c j * a W j e / W * same G a W i j e) ≤
      512 * ((m j : ℝ) * c j) := by
  rw [sum_comm, ← ha.total j hj, sum_mul, mul_sum]
  refine sum_le_sum fun W hW => ?_
  have hw : 0 < (W : ℝ) := by exact_mod_cast scale_pos hW
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum]
  by_cases hr : G.removal j ≤ W
  · have h := ha.nonneg W hW j hj e
    have cj := hc j hj
    refine (mul_le_mul_of_nonneg_left ((same_load ha hW j e).trans (ha.bound W hW e j hj hr))
      (by positivity : 0 ≤ c j * a W j e / (W : ℝ))).trans_eq ?_
    field_simp
  · simp [ha.vanish W hW j hj (not_le.mp hr) e]

lemma small_bill (G : GeoCert s R m L) (a : Shares) (W j : ℕ) :
    (∑ i ∈ s, ∑ e : Bool, small G a W i j e) = ∑ d : Bool, G.bill a W d j := by
  simp only [small, GeoCert.bill]
  rw [sum_comm (s := univ) (t := s)]
  exact sum_congr rfl fun _ _ => sum_comm

include ha hc in
lemma small_total (hj : j ∈ s) :
    (∑ i ∈ s, ∑ W ∈ scales L, ∑ e : Bool, c j * below L a W j / W * small G a W i j e) ≤
      1024 * ((m j : ℝ) * c j) := by
  rw [sum_comm]
  refine le_trans ?_ (show c j * (1024 * (m j : ℝ)) ≤ 1024 * ((m j : ℝ) * c j) by
    exact le_of_eq (by ring))
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left (ha.pay j hj) (hc j hj)))
  rw [mul_sum]
  refine sum_le_sum fun W _ => ?_
  simp only [← mul_sum, ← small_bill]
  exact le_of_eq (by ring)

include ha hc in
lemma all_charges (hn : Nested s R m c) :
    (∑ i ∈ s, ∑ j ∈ s, total G a c i j) ≤ 2048 * ∑ i ∈ s, (m i : ℝ) * c i := by
  simp only [total, cap, sum_add_distrib]
  let U := ∑ i ∈ s, (m i : ℝ) * c i
  have hu : 0 ≤ U := sum_nonneg fun i hi => mul_nonneg (by positivity) (hc i hi)
  refine le_trans (b := 448 * U + 512 * U + 1024 * U) ?_ (by change _ ≤ 2048 * U; linarith)
  unfold U
  rw [mul_sum, mul_sum, mul_sum]
  apply add_le_add
  · apply add_le_add
    · exact sum_le_sum fun i hi => outer_total ha hc hn hi
    · rw [sum_comm]
      exact sum_le_sum fun j hj => same_total ha hc hj
  · rw [sum_comm]
    exact sum_le_sum fun j hj => small_total ha hc hj

end MWISR.Charge
