module

public import LPShare.Scores
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Clearing the binary input denominators

A weight may be any ratio of two natural numbers with positive denominator.
The encodings need not be reduced. The common multiplier is independent of
the chosen tick and of the coordinates that have already been rounded.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
set_option autoImplicit false
variable {s : Family} {c z : Values} {b : ℕ}

/-- Binary lengths of the supplied numerator and denominator of each input. -/
structure Encoding (s : Family) (c : Values) where
  num : Mass
  den : Mass
  numBits : Mass
  denBits : Mass
  positive : ∀ i ∈ s, 0 < den i
  value : ∀ i ∈ s, c i = (num i : ℝ) / den i
  num_lt : ∀ i ∈ s, num i < 2^numBits i
  den_lt : ∀ i ∈ s, den i < 2^denBits i

namespace Encoding
variable (E : Encoding s c)

def factor : ℕ := ∏ i ∈ s, E.den i

def bits : ℕ := ∑ i ∈ s, (E.numBits i + E.denBits i)

def cleared : Values := fun i => (E.factor : ℝ) * c i

theorem factor_pos : 0 < E.factor := prod_pos E.positive

theorem factor_lt (h : s.Nonempty) : E.factor < 2^(∑ i ∈ s, E.denBits i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_lt_prod_of_nonempty₀ E.positive E.den_lt h

/-- The cleared value at i is the numerator times every denominator except its own. -/
theorem cleared_eq {i : ℕ} (hi : i ∈ s) :
    E.cleared i = (((∏ j ∈ s.erase i, E.den j) * E.num i : ℕ) : ℝ) := by
  have hd : (E.den i : ℝ) ≠ 0 := by exact_mod_cast (E.positive i hi).ne'
  rw [cleared,factor,← prod_erase_mul _ _ hi,E.value i hi,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem costs : Costs s (2^E.bits) E.cleared := by
  intro i hi
  rw [E.cleared_eq hi]
  refine ⟨Dyadic.nat _ _,Nat.cast_nonneg _,Nat.cast_le.mpr ?_⟩
  have pd : (∏ j ∈ s.erase i, E.den j) ≤ 2^(∑ j ∈ s, E.denBits j) := by
    calc
      _ ≤ ∏ j ∈ s.erase i, 2^E.denBits j :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j hj =>
          (E.den_lt j (mem_of_mem_erase hj)).le
      _ = _ := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (sum_le_sum_of_subset (erase_subset i s))
  have pn : E.num i ≤ 2^(∑ j ∈ s, E.numBits j) :=
    (E.num_lt i hi).le.trans (Nat.pow_le_pow_right (by decide)
      (single_le_sum (f := E.numBits) (fun _ _ => Nat.zero_le _) hi))
  rw [bits,sum_add_distrib,add_comm,pow_add]
  exact Nat.mul_le_mul pd pn

theorem rescale (R : Rectangles) (z : Values) :
    gain s E.cleared z - loss s R E.cleared z =
      (E.factor : ℝ) * (gain s c z - loss s R c z) := by
  rw [mul_sub]
  congr 1
  · rw [gain,gain,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  · rw [loss,loss,mul_sum]
    apply sum_congr rfl
    intro e _
    simp only [cleared,← mul_min_of_nonneg _ _ (Nat.cast_nonneg E.factor),mul_assoc]

/-- Gain minus loss of any intermediate assignment has a signed difference
of two integer numerators with this common scale. -/
theorem score (R : Rectangles) (hz : Bounded s b z) :
    ∃ p q : ℕ, p ≤ s.card * 2^(E.bits + 2*b) ∧ q ≤ s.card^2 * 2^(E.bits + 2*b) ∧
      (E.factor : ℝ) * (gain s c z - loss s R c z) =
        ((p : ℝ) - (q : ℝ)) / 2^(2*b) := by
  obtain ⟨p,q,hp,hq,e⟩ := score_num R E.costs hz
  rw [E.rescale] at e
  rw [pow_add,← mul_assoc,← mul_assoc]
  exact ⟨p,q,hp,hq,e⟩

/-- The signed integer numerators suffice for each comparison, including ties. -/
theorem compare (R : Rectangles) {y : Values} {p q p' q' : ℕ} (b : ℕ)
    (hz : (E.factor : ℝ) * (gain s c z - loss s R c z) =
      ((p : ℝ) - (q : ℝ)) / 2^(2*b))
    (hy : (E.factor : ℝ) * (gain s c y - loss s R c y) =
      ((p' : ℝ) - (q' : ℝ)) / 2^(2*b)) :
    gain s c z - loss s R c z ≤ gain s c y - loss s R c y ↔ p + q' ≤ p' + q := by
  have hd : 0 < (E.factor : ℝ) := by exact_mod_cast E.factor_pos
  rw [← mul_le_mul_iff_right₀ hd,hz,hy,div_le_div_iff_of_pos_right (by positivity)]
  have em : ((p : ℝ) - q ≤ (p' : ℝ) - q') ↔ ((p : ℝ)+q' ≤ (p' : ℝ)+q) := by
    constructor <;> intro h <;> linarith only [h]
  rw [em]
  exact_mod_cast Iff.rfl

end Encoding
end MWISR.LPShare
