module

public import Median.Sums
public import WeightBits.Solution

@[expose] public section

/-!
# Greedy point increments on the input scale

The scale and size bound refer to the original labels throughout a
recursive construction. Subproblems can append their entries without
changing denominators. A residual clipped at zero is computed by natural
subtraction of the scaled point total from the scaled input weight.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits
open LineCover

variable {s : IDSet} {w : MWISR.Values} {R : MWISR.Rectangles}
  {E : Encoding s w} {a b : Entries} {i : ℕ}

def OnScale (E : Encoding s w) (a : Entries) : Prop :=
  ∀ e ∈ a, ∃ v : ℕ, v ≤ 2^E.bits ∧ (E.factor : ℝ)*e.2 = v

lemma OnScale.nil (E : Encoding s w) : OnScale E [] := by
  simp [OnScale]

lemma OnScale.append (h : OnScale E a) (g : OnScale E b) : OnScale E (a ++ b) :=
  fun e m => (List.mem_append.mp m).elim (h e) (g e)

lemma OnScale.sublist (h : OnScale E a) (s : b ⊆ a) : OnScale E b :=
  fun e m => h e (s m)

lemma OnScale.cons_of (h : OnScale E a) {x : ℝ} (p : MWISR.Point)
    (g : ∃ v : ℕ, v ≤ 2^E.bits ∧ (E.factor : ℝ)*x = v) : OnScale E ((p,x)::a) := by
  intro e m
  rcases List.mem_cons.mp m with rfl|t
  · exact g
  · exact h _ t

lemma OnScale.amount (h : OnScale E a) (P : MWISR.Point → Prop) :
    ∃ v : ℕ, v ≤ a.length * 2^E.bits ∧ (E.factor : ℝ)*LineCover.amount P a = v := by
  induction a with
  | nil => exact ⟨0,Nat.zero_le _,by simp [LineCover.amount]⟩
  | cons e l ih =>
    obtain ⟨u,g,k⟩ := h e List.mem_cons_self
    obtain ⟨v,f,t⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [List.length_cons,Nat.succ_mul,LineCover.amount,mul_add,t]
    by_cases test : P e.1
    · exact ⟨v+u,Nat.add_le_add f g,by rw [ite_eq_left test,k,Nat.cast_add,add_comm]⟩
    · exact ⟨v,f.trans (Nat.le_add_right _ _),by rw [ite_eq_right test,mul_zero,zero_add]⟩

lemma OnScale.subtract (h : OnScale E a) (m : i ∈ s) (P : MWISR.Point → Prop) :
    ∃ v : ℕ, v ≤ a.length * 2^E.bits ∧ (E.factor : ℝ)*LineCover.amount P a = v ∧
      (E.factor : ℝ)*max 0 (w i - LineCover.amount P a) = ((cleared E i - v : ℕ) : ℝ) := by
  obtain ⟨v,l,r⟩ := h.amount P
  refine ⟨v,l,r,?_⟩
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero,mul_sub,cleared_eq E m,r]
  rcases le_total v (cleared E i) with k|k
  · rw [Nat.cast_sub k,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr k))]
  · rw [Nat.sub_eq_zero_of_le k,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr k))]

lemma OnScale.increment (h : OnScale E a) (m : i ∈ s) (P : MWISR.Point → Prop) :
    ∃ v : ℕ, v ≤ 2^E.bits ∧ (E.factor : ℝ)*max 0 (w i - LineCover.amount P a) = v := by
  obtain ⟨v,_,_,e⟩ := h.subtract m P
  exact ⟨_,(Nat.sub_le _ v).trans (cleared_bound E m),e⟩

lemma OnScale.residual (h : OnScale E a) (m : i ∈ s) (P : MWISR.Point → Prop)
    (k : LineCover.amount P a ≤ w i) :
    ∃ v : ℕ, v ≤ 2^E.bits ∧ (E.factor : ℝ)*(w i - LineCover.amount P a) = v := by
  simpa only [max_eq_right (sub_nonneg.mpr k)] using h.increment m P

lemma OnScale.cons (h : OnScale E a) (m : i ∈ s) (p : MWISR.Point)
    (P : MWISR.Point → Prop) :
    OnScale E ((p,max 0 (w i - LineCover.amount P a))::a) :=
  h.cons_of p (h.increment m P)

/-- Point cliques form a partition of the list. For a union of cliques
the numerator bound is the same as for the whole list, even when some
individual points or cliques occur repeatedly. -/
lemma OnScale.price_sum (h : OnScale E a) (v : LineCover.Valid s R a)
    {U : Finset Atom} (sub : U ⊆ rows s R) :
    ∃ k : ℕ, k ≤ a.length * 2^E.bits ∧
      (E.factor : ℝ) * (∑ u ∈ U, pricesOf s R a u) = k := by
  have sets : ((rows s R).filter (fun u => u ∈ U)) = U := by
    ext u
    rw [mem_filter]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  have eq := aggregate v (fun u => u ∈ U)
  rw [sets] at eq
  rw [eq]
  exact h.amount _

lemma OnScale.prices (h : OnScale E a) (v : LineCover.Valid s R a)
    (n : a.length ≤ s.card) :
    Prices (marks s R (pricesOf s R a)) (s.card+E.bits) := by
  intro U sub
  obtain ⟨k,b,e⟩ := h.price_sum v sub
  refine ⟨k,E.factor,E.factor_pos,
    b.trans (product_le (n.trans Nat.lt_two_pow_self.le) le_rfl),
    (factor_bound E).trans (grow (Nat.le_add_left _ _)),?_⟩
  rw [eq_div_iff (cast_pos E.factor_pos).ne',mul_comm]
  exact e

/-- Explicit conversion to the independent binary-price interface.
The sharper direct sum bound above avoids even a factor for the number
of atoms in the main theorem. -/
def OnScale.binary (h : OnScale E a) (R : MWISR.Rectangles) (n : a.length ≤ s.card) :
    BinaryPrices (marks s R (pricesOf s R a)) where
  num u := ⌊(E.factor : ℝ) * pricesOf s R a u⌋₊
  den _ := E.factor
  size _ := s.card+E.bits
  pos _ _ := E.factor_pos
  eq u _ := by
    obtain ⟨k,_,e⟩ := h.amount (fun p => cliqueAt s R p = u)
    change (E.factor:ℝ)*pricesOf s R a u = k at e
    rw [eq_div_iff (cast_pos E.factor_pos).ne',mul_comm]
    change (E.factor:ℝ)*pricesOf s R a u = (⌊(E.factor:ℝ)*pricesOf s R a u⌋₊:ℝ)
    rw [e,Nat.floor_natCast]
  num_le u _ := by
    obtain ⟨k,b,e⟩ := h.amount (fun p => cliqueAt s R p = u)
    change (E.factor:ℝ)*pricesOf s R a u = k at e
    rw [e,Nat.floor_natCast]
    exact b.trans (product_le (n.trans Nat.lt_two_pow_self.le) le_rfl)
  den_le _ _ := (factor_bound E).trans (grow (Nat.le_add_left _ _))

lemma OnScale.encoding_bound (h : OnScale E a) (R : MWISR.Rectangles) (n : a.length ≤ s.card) :
    (h.binary R n).bits ≤ s.card^2 * (s.card+E.bits) := by
  change (∑ _u ∈ rows s R, (s.card+E.bits)) ≤ _
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (rows_card s R)

/-- The bit-length exponent depends only on the accuracy. Price data
are derived from input weights, so no extra encoding length is charged. -/
theorem greedy_polynomial (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
      (E : Encoding s w) (a : Entries),
      s.Nonempty → (∀ i ∈ s, 0 < w i) → LineCover.Valid s R a →
      Covers s R w a → OnScale E a → a.length ≤ s.card →
      ∃ d : ℕ, d+1 ≤ (s.card+E.bits+2)^k ∧
        Covered (build s R w (pricesOf s R a) (parameters (tolerance ε) s.card)) d := by
  obtain ⟨k,hk⟩ := polynomial (toleranceDen ε)
  refine ⟨k,?_⟩
  intro s R w E a ne pos v cov h n
  let A := build s R w (pricesOf s R a) (parameters (tolerance ε) s.card)
  obtain ⟨hp,hq,_⟩ := choose_tolerance he
  have valid : A.Valid := build_valid_prices (scale_valid _ hp hq.le) pos
    (fun _ _ => v.nn _) (fun i m => (cov _ m).trans_eq (aggregate_hit v m).symm)
  have pc : Prices A.cloud (source s.card E.bits 0) :=
    fun _ m => (h.prices v n _ m).mono (by unfold source; omega)
  have cert := encoded (A := A) (p := 0) E ne (toleranceDen_pos ε) (tolerance_eq ε) pc
  refine ⟨_,?_,cert.covered valid⟩
  change width (parameters (tolerance ε) s.card) (toleranceDen ε) s.card E.bits 0 ≤ _
  rw [tolerance_eq]
  exact hk _ _ 0

end GridMW.WeightBits
