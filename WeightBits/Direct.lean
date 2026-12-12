module

public import WeightBits.Formula

@[expose] public section

/-!
# Length of the explicit integer operands

The count-based formulas are valid for every trial. In each comparison
both products fit the common budget. In each quotient the divisor is
positive and both operands fit the same budget.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

def Check (d x y : ℕ) (P : Prop) : Prop :=
  x ≤ 2^d ∧ y ≤ 2^d ∧ (P ↔ x ≤ y)

structure Direct (A : Board) (E : Encoding A.labels A.w) (c : Atom → ℕ) (q d : ℕ) : Prop where
  scan : ∀ r < A.scale.T, ∀ j ≤ A.scale.D, ∀ S ⊆ A.cloud.atoms,
    Check d (exponent A.scale r * A.labels.card^2)
      ((∑ u ∈ S, c u)*exponent A.scale (offset A.scale j+1))
      ((A.trial r).cap A.scale j ≤ ∑ u ∈ S, A.cloud.price u)
  small : ∀ r < A.scale.T, ∀ j ≤ A.scale.D, ∀ Q : CutCount.Box,
    Check d ((∑ u ∈ A.cloud.inside Q, c u)*exponent A.scale (offset A.scale j))
      (exponent A.scale (r+A.scale.T+1) * A.labels.card^2)
      (Small A (A.trial r) j Q)
  floor : ∃ K : ℕ, 0 < K ∧ K ≤ 2^d ∧ (E.factor : ℝ)*A.best = K ∧
    ∀ r < A.scale.T, ∀ j ≤ A.scale.D, ∀ I ⊆ A.labels,
      dividend A E q j I ≤ 2^d ∧ divisor A K r ≤ 2^d ∧ 0 < divisor A K r ∧
      ⌊A.W I / roundingUnit A (A.trial r) j⌋₊ = dividend A E q j I / divisor A K r

variable {A : Board} {q d : ℕ}

lemma Encoded.exponent_bound (e : Encoded A d) (k : ℕ) (m : k ≤ WeightBits.powers A.scale) :
    exponent A.scale k ≤ 2^d := by
  have z := (e.powers k m).ceil
  rw [← exponent_cast,Nat.ceil_natCast] at z
  exact z

lemma shift_bound (a : Scale) (j : ℕ) : offset a j + 1 ≤ powers a := by
  have t := Nat.mul_le_mul_right a.T (Nat.add_le_add_right (Nat.sub_le a.D j) 1)
  unfold offset powers
  omega

lemma upper_bound (a : Scale) {r : ℕ} (h : r < a.T) : r+a.T+1 ≤ powers a := by
  have t : a.T ≤ (a.D+1)*a.T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold powers
  omega

theorem direct (E : Encoding A.labels A.w) (h : A.Valid) (ne : A.labels.Nonempty)
    (pq : 0 < q) (acc : A.scale.α = 1/(q:ℝ)) (c : Counts A) :
    Direct A E c.count q (10*chunk A.scale q A.labels.card E.bits 0) := by
  let a := A.scale
  let n := A.labels.card
  let d := chunk a q n E.bits 0
  have enc : Encoded A d := encoded_counts E h ne pq acc c
  have sum : n+E.bits ≤ d := by unfold d chunk source; omega
  have qle : q ≤ 2^d := (by unfold d chunk; omega : q ≤ d).trans Nat.lt_two_pow_self.le
  have cap := enc.capacity.ceil
  rw [Nat.ceil_natCast] at cap
  have exp (r : ℕ) (hr : r < a.T) : exponent a r ≤ 2^d :=
    enc.exponent_bound r (by unfold powers; change r < A.scale.T at hr; omega)
  have csum (S : Finset Atom) (s : S ⊆ A.cloud.atoms) : (∑ u ∈ S, c.count u) ≤ 2^d :=
    (c.sum_bound s).trans ((by unfold d n chunk source visitBits; omega :
      12*A.labels.card^3 ≤ d).trans Nat.lt_two_pow_self.le)
  have sq : n^2 ≤ 2^d := (by unfold d chunk source visitBits; omega :
      n^2 ≤ d).trans Nat.lt_two_pow_self.le
  have prod {x y : ℕ} (hx : x ≤ 2^d) (hy : y ≤ 2^d) : x*y ≤ 2^(10*d) :=
    (product_le hx hy).trans (grow (by omega))
  constructor
  · intro r hr j hj S s
    exact ⟨prod (exp r hr) sq,
      prod (csum S s) (enc.exponent_bound _ (shift_bound _ j)),cap_compare h ne c r hj s⟩
  · intro r hr j hj Q
    have l : offset A.scale j ≤ powers A.scale :=
      (Nat.le_succ _).trans (shift_bound _ _)
    exact ⟨prod (csum (A.cloud.inside Q) (filter_subset _ _)) (enc.exponent_bound _ l),
      prod (enc.exponent_bound _ (upper_bound _ hr)) sq,small_compare h ne c r hj Q⟩
  · obtain ⟨K,pk,b,e⟩ := best_integer E h ne
    have bk : K ≤ 2^d := b.trans (grow (by omega))
    refine ⟨K,pk,bk.trans (grow (show d ≤ 10*d by omega)),e,?_⟩
    intro r hr j hj I s
    have clear : clearedSum E I ≤ 2^d := (clearedSum_bound E s).trans
      ((product_le Nat.lt_two_pow_self.le le_rfl).trans (grow sum))
    have off := enc.exponent_bound (offset A.scale j) ((Nat.le_succ _).trans (shift_bound _ j))
    exact ⟨(product_le (product_le (product_le clear off) qle) cap).trans
      (grow (show d+d+d+d ≤ 10*d by omega)),prod bk (exp _ hr),
      Nat.mul_pos pk (exponent_pos h _),floor_eq E h r hj acc e pk s⟩

end GridMW.WeightBits
