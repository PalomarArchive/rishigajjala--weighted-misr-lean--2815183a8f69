module

public import MWISR.Shares

@[expose] public section

/-!
# Descending allocation

`row` is a simultaneous update. Each request and each remainder uses the
previous table. Before the first update that table is zero, so the bill
at the fictitious parent of the largest scale vanishes. The finite rows
are restricted to the input labels. Outside them the table is zero.

The proof below specializes the step lemma in MWISR.ShareStep to this
function, without choosing any witness of the existential statement.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
open ShareProof
set_option autoImplicit false
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {w v i : ℕ} {u : Finset ℕ} {r : Values}

/-- Freeze both requests before assigning the remainder to the positive sign. -/
def row (G : GeoCert s R m L) (a : Shares) (w : ℕ) (r : Values) : Shares :=
  let q := request G a w r
  fun v i d =>
    if v = w then
      if i ∈ s ∧ G.removal i ≤ w then
        q i d + (if G.removal i = w ∧ d = true then r i - ∑ e : Bool, q i e else 0)
      else 0
    else a v i d

theorem row_keep (G : GeoCert s R m L) (a : Shares) (w : ℕ) (r : Values)
    (v : ℕ) (hv : v ≠ w) : row G a w r v = a v := by
  funext i d
  simp [row,hv]

theorem row_ready (hw : w ∈ scales L) (P : Prior G a (4*w))
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ (m i : ℝ)) :
    Ready G (row G a w r) w r := by
  have hw' := scale_pos hw
  let q := request G a w r
  let rest := fun i => r i - ∑ d : Bool, q i d
  let b := row G a w r
  have hp : b (4*w) = a (4*w) := row_keep _ _ _ _ _ (by omega)
  have hon : ∀ i ∈ s, G.removal i ≤ w → ∀ d, b w i d =
      q i d + (if G.removal i = w ∧ d = true then rest i else 0) := by
    intro i hi h d
    simp [b,row,hi,h,rest,q]
  have off : ∀ i, w < G.removal i → ∀ d, b w i d = 0 := by
    intro i h d
    simp [b,row,not_le_of_gt h]
  have nnq : ∀ i ∈ s, ∀ d, 0 ≤ q i d := by
    intro i hi d
    exact div_nonneg (mul_nonneg (hr i hi).1 (P.nonneg d i)) (by positivity)
  have enough : ∀ i ∈ s, G.removal i ≤ w → 0 ≤ rest i :=
    fun i hi h => sub_nonneg.mpr (request_cap hw P hi (hr i hi).1 h)
  have pay : ∀ i ∈ s, G.removal i ≤ w → ∀ d, q i d ≤ b w i d := by
    intro i hi h d
    rw [hon i hi h]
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
    intro i hi h
    simp [hon i hi h.le, h, sum_add_distrib, rest]
  have cap : ∀ i ∈ s, (∑ d : Bool, b w i d) ≤ r i := by
    intro i hi
    rcases lt_trichotomy (G.removal i) w with h|h|h
    · simp only [hon i hi h.le, h.ne, false_and, ite_false, add_zero]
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
    · rw [hon i hi hact, ite_eq_right h, add_zero]
      exact hq
    · rw [off i (lt_of_not_ge hact)]
      exact (nnq i hi d).trans hq
  refine ⟨row_bound (prior_congr P hp) Q hw, Q.zero, cap, last, ?_⟩
  intro i hi h
  rw [bill_congr G hp]
  calc
    _ = 1024 * (∑ d : Bool, q i d) := by
      dsimp only [q]
      rw [request_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => pay i hi h d) (by norm_num)

end MWISR.LPShare
