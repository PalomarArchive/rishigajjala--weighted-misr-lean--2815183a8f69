module

public import MWISR.ShareLoad

@[expose] public section

/-! Choose both signs using the same reserve before assigning any remainder. -/
noncomputable section
open Classical Finset
namespace MWISR.ShareProof

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable (G : GeoCert s R m L) (a : Shares) (w : ℕ) (r : Values)

def request (i : ℕ) (d : Bool) : ℝ :=
  r i * G.bill a (4*w) d i / (1024 * ((4*w : ℕ) : ℝ))

structure Ready : Prop where
  prior : Prior G a w
  zero : ∀ i ∈ s, w < G.removal i → ∀ e, a w i e = 0
  cap : ∀ i ∈ s, (∑ e : Bool, a w i e) ≤ r i
  last : ∀ i ∈ s, G.removal i = w → (∑ e : Bool, a w i e) = r i
  charge : ∀ i ∈ s, G.removal i ≤ w →
    r i * (∑ d : Bool, G.bill a (4*w) d i) / ((4*w : ℕ) : ℝ) ≤
      1024 * (∑ e : Bool, a w i e)

variable {G a w r} {i : ℕ} {b : Shares}

lemma prior_congr (P : Prior G a w) (h : b w = a w) : Prior G b w := by
  refine ⟨by rw [h]; exact P.nn, ?_⟩
  intro d j hj hr
  have hp := P.bound d j hj hr
  simpa only [GeoCert.load,h] using hp

lemma bill_congr (G : GeoCert s R m L) (h : b w = a w) :
    G.bill b w = G.bill a w := by
  funext d j
  simp only [GeoCert.bill, h]

lemma request_sum (G : GeoCert s R m L) (a : Shares) (w : ℕ) (r : Values) (i : ℕ) :
    (∑ d : Bool, request G a w r i d) =
      r i * (∑ d : Bool, G.bill a (4*w) d i) / (1024 * ((4*w : ℕ) : ℝ)) := by
  simp only [request, div_eq_mul_inv, mul_sum, sum_mul]

lemma request_cap (hw : w ∈ scales L) (P : Prior G a (4*w)) (hi : i ∈ s)
    (hr : 0 ≤ r i) (hact : G.removal i ≤ w) :
    (∑ d : Bool, request G a w r i d) ≤ r i := by
  have hv := scale_pos hw
  rw [request_sum, div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hr
  calc
    _ ≤ ∑ _ : Bool, 512 * ((4*w : ℕ) : ℝ) := by
      exact sum_le_sum fun d _ => P.bill_le d hi (by omega)
    _ = _ := by simp; ring

/-- Fill one row while retaining every entry at other scales. -/
lemma make_row (hw : w ∈ scales L) (P : Prior G a (4*w))
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ (m i : ℝ)) :
    ∃ b : Shares, (∀ v, v ≠ w → b v = a v) ∧ Ready G b w r := by
  have hw' := scale_pos hw
  let q := request G a w r
  let rest := fun i => r i - ∑ d : Bool, q i d
  let b : Shares := fun v i d =>
    if v = w then
      if G.removal i ≤ w then q i d + (if G.removal i = w ∧ d = true then rest i else 0)
      else 0
    else a v i d
  have keep : ∀ v, v ≠ w → b v = a v := by
    intro v hv
    funext i d
    simp [b,hv]
  have hp := keep (4*w) (by omega)
  have hon : ∀ i, G.removal i ≤ w → ∀ d, b w i d =
      q i d + (if G.removal i = w ∧ d = true then rest i else 0) := by
    intro i h d
    simp [b,h]
  have off : ∀ i, w < G.removal i → ∀ d, b w i d = 0 := by
    intro i h d
    simp [b, not_le_of_gt h]
  have nnq : ∀ i ∈ s, ∀ d, 0 ≤ q i d := by
    intro i hi d
    exact div_nonneg (mul_nonneg (hr i hi).1 (P.nonneg d i)) (by positivity)
  have enough : ∀ i ∈ s, G.removal i ≤ w → 0 ≤ rest i :=
    fun i hi h => sub_nonneg.mpr (request_cap hw P hi (hr i hi).1 h)
  have pay : ∀ i ∈ s, G.removal i ≤ w → ∀ d, q i d ≤ b w i d := by
    intro i hi h d
    rw [hon i h]
    apply le_add_of_nonneg_right
    split
    · exact enough i hi h
    · exact le_rfl
  have nn : ∀ i ∈ s, ∀ d, 0 ≤ b w i d := by
    intro i hi d
    by_cases h : G.removal i ≤ w
    · exact (nnq i hi d).trans (pay i hi h d)
    · exact le_of_eq (off i (lt_of_not_ge h) d).symm
  have last : ∀ i ∈ s, G.removal i = w → (∑ d : Bool, b w i d) = r i := by
    intro i _ h
    simp [hon i h.le, h, sum_add_distrib, rest]
  have cap : ∀ i ∈ s, (∑ d : Bool, b w i d) ≤ r i := by
    intro i hi
    rcases lt_trichotomy (G.removal i) w with h|h|h
    · simp only [hon i h.le, h.ne, false_and, ite_false, add_zero]
      exact request_cap hw P hi (hr i hi).1 h.le
    · exact (last i hi h).le
    · simpa [off i h] using (hr i hi).1
  have Q : Row G b w := by
    refine ⟨nn, fun i _ => off i, fun i hi => (cap i hi).trans (hr i hi).2, ?_⟩
    intro i hi d h
    rw [bill_congr G hp]
    have hq : q i d ≤ (m i : ℝ) * G.bill a (4*w) d i / (1024 * ((4*w : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hr i hi).2 (P.nonneg d i)) (by positivity)
    by_cases hact : G.removal i ≤ w
    · rw [hon i hact, ite_eq_right h, add_zero]
      exact hq
    · rw [off i (lt_of_not_ge hact)]
      exact (nnq i hi d).trans hq
  refine ⟨b, keep, row_bound (prior_congr P hp) Q hw, Q.zero, cap, last, ?_⟩
  intro i hi h
  rw [bill_congr G hp]
  calc
    _ = 1024 * (∑ d : Bool, q i d) := by
      dsimp only [q]
      rw [request_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => pay i hi h d) (by norm_num)

end MWISR.ShareProof
