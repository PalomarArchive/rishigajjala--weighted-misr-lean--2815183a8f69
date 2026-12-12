module

public import Global.Model
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-- A rational choice of accuracy for every fixed positive ε. -/
def tolerance (ε : ℝ) : ℝ := 1 / ((⌈10*(2+ε)/ε⌉₊ : ℝ) + 21)

lemma choose_tolerance {ε : ℝ} (he : 0 < ε) : 0 < tolerance ε ∧
    tolerance ε < 1/20 ∧ 10*(2+ε)*tolerance ε < ε := by
  let t : ℝ := ↑⌈10*(2+ε)/ε⌉₊
  have h : 0 ≤ t := by unfold t; positivity
  have p : 0 < t + 21 := by linarith
  change 0 < 1/(t+21) ∧ 1/(t+21) < 1/20 ∧ 10*(2+ε)*(1/(t+21)) < ε
  refine ⟨one_div_pos.mpr p, (div_lt_div_iff₀ p (by norm_num)).mpr (by linarith),?_⟩
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ p]
  have a : 10*(2+ε) ≤ t * ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  linarith

def trials (α : ℝ) := ⌈1/α⌉₊
def overhead (α : ℝ) := 262144 + (32*(trials α + 3)+1) + ⌈100/α⌉₊
def parameters (α : ℝ) (n : ℕ) : Scale :=
  ⟨α,overhead α + Nat.clog 2 ⌈(n:ℝ)/α⌉₊,trials α⟩

variable {α : ℝ}

lemma scale_valid (n : ℕ) (hp : 0 < α) (hq : α ≤ 1/20) :
    (parameters α n).Valid n := by
  let d := (parameters α n).D
  have d0 : d = 262144 + (32*(trials α + 3)+1) + ⌈100/α⌉₊ +
      Nat.clog 2 ⌈(n:ℝ)/α⌉₊ := rfl
  have dm : Nat.clog 2 ⌈(n:ℝ)/α⌉₊ < d-4 := by omega
  have b : (n:ℝ)/α < 2^(d-4) := by
    apply lt_of_le_of_lt (Nat.le_ceil _)
    have f := (Nat.le_pow_clog (by decide : 1 < 2) ⌈(n:ℝ)/α⌉₊).trans_lt
      (Nat.pow_lt_pow_right (by decide) dm)
    exact_mod_cast f
  have c := (div_lt_iff₀ hp).mp b
  refine ⟨hp,hq,show 262144 ≤ d from by omega,?_,?_,?_,?_,c⟩
  · change 100 ≤ (d:ℝ)*α
    apply (div_le_iff₀ hp).mp
    exact Nat.ceil_le.mp (by omega)
  · exact (div_le_iff₀ hp).mp (Nat.le_ceil (1/α))
  · change 32*(trials α+3)+1 ≤ d
    omega
  · have small : α ≤ 1/4 := by linarith
    have g := c.trans_le (mul_le_mul_of_nonneg_left small (by positivity))
    have k : 4*(n:ℝ) < 2^(d-4) := by linarith
    exact_mod_cast k

/-- For fixed α, D is bounded by a constant plus the bit length of n. -/
lemma scale_log (n : ℕ) :
    (parameters α n).D ≤ overhead α + (Nat.clog 2 n + Nat.clog 2 (trials α)) := by
  refine Nat.add_le_add_left ?_ _
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
  have ea := Nat.le_pow_clog (by decide : 1 < 2) (trials α)
  have eb := Nat.le_pow_clog (by decide : 1 < 2) n
  refine le_trans ?_ (Nat.mul_le_mul eb ea)
  rw [Nat.ceil_le, Nat.cast_mul, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

end GridMW
