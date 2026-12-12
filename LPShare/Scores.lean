module

public import LPShare.Bits
public import MWISR.TickSingle
public import MWISR.Average
public import MWISR.AlgRound

@[expose] public section

/-!
# Numerators through vector selection and coordinate rounding

The bit bound continues to hold when comparing the endpoints for the next
coordinate. Gain and loss can use a common denominator after integer scaling
of the weights. Both numerators are bounded separately, so the same integer
subtraction is exact when the score is negative.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
open ShareProof
set_option autoImplicit false
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {w v i : ℕ} {u : Finset ℕ} {r : Values}

variable {z c : Values} {b M : ℕ}

/-- Each portion fits in the interval from zero to its original mass. -/
theorem allocate_num (G : GeoCert s R m L) (hv : v ∈ scales L) (hi : i ∈ s) (d : Bool) :
    ∃ n : ℕ, n ≤ m i * 2^shareBits L ∧ allocate G v i d = (n : ℝ) / 2^shareBits L := by
  have P := allocate_ok G
  apply (allocate_bits G v i d).numerator (P.nonneg _ hv _ hi d)
  calc
    _ ≤ ∑ e : Bool, allocate G v i e :=
      single_le_sum (fun e _ => P.nonneg _ hv _ hi e) (mem_univ d)
    _ ≤ ∑ w ∈ scales L, ∑ e : Bool, allocate G w i e :=
      single_le_sum (fun w hw => sum_nonneg fun e _ => P.nonneg w hw i hi e) hv
    _ = _ := P.total i hi

/-- The same binary grid represents all the partially rounded vectors. -/
def Bounded (s : Family) (b : ℕ) (z : Values) : Prop :=
  ∀ i ∈ s, Dyadic b (z i) ∧ 0 ≤ z i ∧ z i ≤ 1

theorem Bounded.numerator (hz : Bounded s b z) (hi : i ∈ s) :
    ∃ n : ℕ, n ≤ 2^b ∧ z i = (n : ℝ) / 2^b := by
  obtain ⟨h,p,q⟩ := hz i hi
  simpa using h.numerator p (n := 1) (by simpa)

theorem Bounded.change (hz : Bounded s b z) (i : ℕ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    Bounded s b (fun j => if j = i then x else z j) := by
  intro j hj
  by_cases he : j = i
  · simp only [ite_eq_left he]
    rcases hx with rfl|rfl
    · exact ⟨Dyadic.zero _,le_rfl,zero_le_one⟩
    · exact ⟨by simpa using Dyadic.nat b 1,zero_le_one,le_rfl⟩
  · simp only [ite_eq_right he]
    exact hz _ hj

theorem Bounded.round (hz : Bounded s b z) (R : Rectangles) (c : Values) (l : List ℕ) :
    Bounded s b (Extraction.fixList s R c z l) := by
  induction l with
  | nil => exact hz
  | cons i l ih =>
    let y := Extraction.fixList s R c z l
    have hx : Extraction.endpoint s R c y i = 0 ∨ Extraction.endpoint s R c y i = 1 := by
      unfold Extraction.endpoint
      split <;> simp
    rw [Extraction.fixList]
    exact ih.change i hx

theorem tick_bounded (G : GeoCert s R m L) (t : Bool × ℕ) :
    Bounded s (tickBits L) (thin (G.z (allocate G) t)) := by
  intro i hi
  obtain ⟨p,q⟩ := tick_range G _ (allocate_ok G) i hi t
  refine ⟨tick_bits G t i, ?_, ?_⟩
  · exact div_nonneg p (by norm_num)
  · unfold thin
    linarith only [q]

theorem selected_bounded (G : GeoCert s R m L) (c : Values) :
    Bounded s (tickBits L) (selectedVector s R c (ticks L) (G.z (allocate G))) :=
  tick_bounded G _

theorem rounding_bounded (G : GeoCert s R m L) (c : Values) (l : List ℕ) :
    Bounded s (tickBits L) (Extraction.fixList s R c
        (selectedVector s R c (ticks L) (G.z (allocate G))) l) :=
  (selected_bounded G c).round R c l

/-- Integer costs bounded by `M`, after clearing denominators. -/
def Costs (s : Family) (M : ℕ) (c : Values) : Prop :=
  ∀ i ∈ s, Dyadic 0 (c i) ∧ 0 ≤ c i ∧ c i ≤ M

private theorem product_term {x y : ℝ} (hx : Dyadic 0 x ∧ 0 ≤ x ∧ x ≤ M)
    (hy : Dyadic b y ∧ 0 ≤ y ∧ y ≤ 1) :
    Dyadic b (x*y) ∧ 0 ≤ x*y ∧ x*y ≤ M :=
  ⟨by simpa only [zero_add] using hx.1.mul hy.1, mul_nonneg hx.2.1 hy.2.1,
   (mul_le_of_le_one_right hx.2.1 hy.2.2).trans hx.2.2⟩

private theorem sum_terms {α : Type*} {u : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ u, Dyadic b (f i) ∧ 0 ≤ f i ∧ f i ≤ M) :
    ∃ n : ℕ, n ≤ u.card * M * 2^b ∧ (∑ i ∈ u, f i) = (n:ℝ) / 2^b := by
  apply (Dyadic.sum (fun i hi => (h i hi).1)).numerator (sum_nonneg fun i hi => (h i hi).2.1)
  calc
    _ ≤ ∑ _ ∈ u, (M : ℝ) := sum_le_sum fun i hi => (h i hi).2.2
    _ = _ := by simp

theorem gain_num (hc : Costs s M c) (hz : Bounded s b z) :
    ∃ n : ℕ, n ≤ s.card * M * 2^(2*b) ∧ gain s c z = (n : ℝ) / 2^(2*b) := by
  apply sum_terms
  intro i hi
  obtain ⟨d,p,q⟩ := hz i hi
  exact product_term (hc i hi) ⟨d.mono (by omega),p,q⟩

theorem loss_num (R : Rectangles) (hc : Costs s M c) (hz : Bounded s b z) :
    ∃ n : ℕ, n ≤ s.card^2 * M * 2^(2*b) ∧ loss s R c z = (n : ℝ) / 2^(2*b) := by
  have h : ∀ e ∈ edges s R,
      let x := min (c e.1) (c e.2) * (z e.1 * z e.2)
      Dyadic (2*b) x ∧ 0 ≤ x ∧ x ≤ M := by
    intro e he
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp he).1
    obtain ⟨d,p,q⟩ := hz _ hi
    obtain ⟨d',p',q'⟩ := hz _ hj
    apply product_term
    · rcases le_total (c e.1) (c e.2) with l|l
      · rw [min_eq_left l]; exact hc _ hi
      · rw [min_eq_right l]; exact hc _ hj
    · rw [two_mul]
      exact ⟨d.mul d',mul_nonneg p p',(mul_le_of_le_one_right p q').trans q⟩
  obtain ⟨n,hn,e⟩ := sum_terms (f := fun e : ℕ × ℕ => min (c e.1) (c e.2) * (z e.1 * z e.2)) h
  have E : (edges s R).card ≤ s.card^2 :=
    (card_filter_le _ _).trans (by rw [card_product,pow_two])
  exact ⟨n,hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ E)),e⟩

theorem score_num (R : Rectangles) (hc : Costs s M c) (hz : Bounded s b z) :
    ∃ p q : ℕ, p ≤ s.card * M * 2^(2*b) ∧ q ≤ s.card^2 * M * 2^(2*b) ∧
      gain s c z - loss s R c z = ((p : ℝ) - (q : ℝ)) / 2^(2*b) := by
  obtain ⟨p,hp,ep⟩ := gain_num hc hz
  obtain ⟨q,hq,eq⟩ := loss_num R hc hz
  exact ⟨p,q,hp,hq,by rw [ep,eq,sub_div]⟩

end MWISR.LPShare
