module

public import MWISR.Shares

@[expose] public section

/-! A finite arithmetic interface for numbers with bounded binary denominators. -/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
set_option autoImplicit false

/-- At most `b` fractional bits suffice to represent `x` exactly. -/
def Dyadic (b : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x * (2 : ℝ)^b = z

namespace Dyadic

variable {b c : ℕ} {x y : ℝ}

theorem zero (b : ℕ) : Dyadic b 0 := ⟨0, by simp⟩

theorem integral (z : ℤ) : Dyadic 0 (z : ℝ) := ⟨z, by simp⟩

theorem mono (h : Dyadic b x) (e : b ≤ c) : Dyadic c x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨z,hz⟩ := h
  refine ⟨z * 2^d, ?_⟩
  rw [pow_add, ← mul_assoc, hz]
  push_cast
  rfl

theorem nat (b n : ℕ) : Dyadic b (n : ℝ) := by
  simpa using (integral n).mono (Nat.zero_le b)

theorem add (hx : Dyadic b x) (hy : Dyadic b y) : Dyadic b (x+y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z+w, by rw [add_mul,hz,hw,Int.cast_add]⟩

theorem sub (hx : Dyadic b x) (hy : Dyadic b y) : Dyadic b (x-y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z-w, by rw [sub_mul,hz,hw,Int.cast_sub]⟩

theorem mul (hx : Dyadic b x) (hy : Dyadic c y) : Dyadic (b+c) (x*y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z*w, ?_⟩
  rw [pow_add,mul_mul_mul_comm,hz,hw,Int.cast_mul]

theorem div_pow (hx : Dyadic b x) (k : ℕ) : Dyadic (b+k) (x / 2^k) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,?_⟩
  rw [pow_add,mul_comm ((2:ℝ)^b), ← mul_assoc, div_mul_cancel₀ _ (by positivity), hz]

theorem sum {α : Type*} {S : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ S, Dyadic b (f i)) : Dyadic b (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero b
  | @insert x S e ih =>
    rw [sum_insert e]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem cond (h : Dyadic b x) (P : Prop) [Decidable P] :
    Dyadic b (if P then x else 0) := by
  split_ifs
  · exact h
  · exact zero b

/-- A nonnegative quantity with a known upper bound has a bounded
natural numerator at the same precision. -/
theorem numerator (hx : Dyadic b x) (p : 0 ≤ x) {n : ℕ} (q : x ≤ (n : ℝ)) :
    ∃ z : ℕ, z ≤ n * 2^b ∧ x = (z : ℝ) / 2^b := by
  obtain ⟨z,hz⟩ := hx
  have h0 : (0:ℝ) ≤ z := hz ▸ mul_nonneg p (by positivity)
  have hz0 : 0 ≤ z := by exact_mod_cast h0
  refine ⟨z.toNat, ?_, ?_⟩
  · have h1 : (z : ℝ) ≤ (n : ℝ) * 2^b := hz ▸ mul_le_mul_of_nonneg_right q (by positivity)
    have h2 : z ≤ (n:ℤ) * 2^b := by exact_mod_cast h1
    exact_mod_cast Int.toNat_le.mpr (by exact_mod_cast h2 : z ≤ ((n * 2^b : ℕ) : ℤ))
  · rw [eq_div_iff (by positivity),hz,← Int.cast_natCast,Int.toNat_of_nonneg hz0]

end Dyadic
end MWISR.LPShare
