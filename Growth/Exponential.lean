module

public import Growth.Basic

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

/-- A power can be bounded by an exponential using just integer division.
Split m into k blocks. Each block has size at most floor(m/k)+1. -/
lemma power_vs_two (m k : ℕ) : m^k ≤ k^k * 2^m := by
  by_cases z : k = 0
  · rw [z,pow_zero,pow_zero,one_mul]
    exact Nat.one_le_two_pow
  have p := Nat.pos_of_ne_zero z
  have u : m ≤ k * ((m/k)+1) := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)).le
  have v : m/k+1 ≤ 2^(m/k) := Nat.lt_two_pow_self
  calc
    _ ≤ (k * 2^(m/k))^k := Nat.pow_le_pow_left (u.trans (Nat.mul_le_mul_left k v)) k
    _ = k^k * 2^(k*(m/k)) := by rw [mul_pow,← pow_mul,mul_comm (m/k)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _))

variable {ι : Type*} {b f g h : ι → ℕ}

lemma exp_len (b : ι → ℕ) : Poly b (fun i => 2^len b i) :=
  ((const b 2).mul ((refl b).add (const b 2))).mono (len_upper b)

/-- An exponent polynomial in log log(n+2) gives a polynomial in n.
The coefficient and exponent are uniform in n. -/
lemma exponential (pf : Poly (len (len b)) f) : Poly b (fun i => 2 ^ f i) := by
  obtain ⟨k,hk⟩ := pf
  let c := k^k * 8
  have bound (i : ι) : f i ≤ c * (len b i+2) := by
    refine (hk i).trans ((power_vs_two _ k).trans ?_)
    rw [pow_add]
    have s := Nat.mul_le_mul_left (k^k) (Nat.mul_le_mul_right (2^2) (len_upper (len b) i))
    apply s.trans
    unfold c
    exact le_of_eq (by ring)
  refine (((exp_len b).mul (const b (2^2))).pow c).mono ?_
  intro i
  rw [← pow_add,← pow_mul,mul_comm _ c]
  exact Nat.pow_le_pow_right (by decide) (bound i)

lemma log2_len {n : ℕ} (h : 0 < n) : Nat.log2 n ≤ Nat.clog 2 n := by
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt h.ne',pow_succ]
  have b := Nat.le_pow_clog (by decide : 1 < 2) n
  omega

lemma Poly.bits (x : Poly b f) :
    Poly (len b) (fun i => Nat.log2 (2*(f i+1)) + 1) := by
  have a := ((const b 2).mul (x.add (const b 1))).log
  refine (a.add (const _ 1)).mono ?_
  intro i
  apply Nat.add_le_add_right
  refine (log2_len (by omega)).trans ?_
  exact Nat.clog_le_of_le_pow ((Nat.le_add_right _ 2).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _))

end Growth
