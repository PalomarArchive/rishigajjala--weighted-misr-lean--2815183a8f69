module

public import Counting.Energy

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Points

variable {A : Instance} {u : Atom} {L : List Atom} {i j k n : ℕ} {x : MWISR.Values}

abbrev Opt (A : Instance) (x : MWISR.Values) := MWISR.PackingLP.Optimal A.s A.R A.w x
abbrev value (A : Instance) (x : MWISR.Values) := MWISR.gain A.s A.w x

def periods (A : Instance) (x : MWISR.Values) :=
  ⌈2 * (A.n:ℝ) * (value A x + A.W) / A.W⌉₊

lemma Ready.nn (a : Ready A) (p : Opt A x) : 0 ≤ value A x :=
  sum_nonneg (fun i m => mul_nonneg (a.pos i m).le (p.1.1 i m))

lemma Ready.value_limit (a : Ready A) (p : Opt A x) : value A x ≤ A.n * A.W := by
  have each (i : ℕ) (m : i ∈ A.s) : A.w i * x i ≤ A.W := by
    let q : MWISR.Point := ((A.R i).X.lo,(A.R i).Y.lo)
    have h : i ∈ cliqueAt A.s A.R q := mem_filter.mpr ⟨m,MWISR.PackingLP.corner _⟩
    have one := (single_le_sum (f := x) (fun j hj =>
      p.1.1 j (mem_filter.mp hj).1) h).trans (p.1.2 q)
    exact (mul_le_of_le_one_right (a.pos i m).le one).trans (a.below m)
  have h := sum_le_card_nsmul _ _ _ each
  rw [nsmul_eq_mul] at h
  exact h

lemma Ready.period_pos (a : Ready A) (p : Opt A x) : 0 < periods A x :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (mul_pos (by norm_num) a.sizeR)
    (add_pos_of_nonneg_of_pos (a.nn p) a.top)) a.top)

lemma Ready.period_max (a : Ready A) (p : Opt A x) : periods A x ≤ 4*A.n^2 := by
  have n : (1:ℝ) ≤ A.n := by exact_mod_cast a.size
  have w : A.W ≤ (A.n:ℝ) * A.W := le_mul_of_one_le_left a.top.le n
  unfold periods
  rw [Nat.ceil_le,div_le_iff₀ a.top]
  push_cast
  have s := add_le_add (a.value_limit p) w
  have q := mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2*A.n from by positivity)
  linarith only [q]

/-- At each step the largest clique score normalizes the individual
priorities to a feasible primal solution. This LP comparison never
enters the definition of the visit sequence. -/
lemma Ready.benefit (a : Ready A) (p : Opt A x) (L : List Atom) :
    (∑ i ∈ A.s, A.w i * (A.reward L i : ℝ)) ≤ value A x * (A.best L:ℝ) := by
  by_cases h : 0 < A.best L
  · have pos : 0 < (A.best L:ℝ) := Nat.cast_pos.mpr h
    apply (div_le_iff₀ pos).mp
    have f := scaling (c := fun i => (A.reward L i:ℝ)) pos
      (fun _ _ => Nat.cast_nonneg _) (s := A.s) (R := A.R)
      (fun u mu => by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr (a.maximal _ mu))
    have y := p.2 _ f
    rw [div_eq_mul_inv,sum_mul]
    simp only [MWISR.gain,div_eq_mul_inv,← mul_assoc] at y
    exact y
  · have z : A.best L = 0 := Nat.eq_zero_of_not_pos h
    rw [z,Nat.cast_zero,mul_zero]
    apply le_of_eq
    refine sum_eq_zero ?_
    intro i m
    have zi : A.reward L i = 0 := Nat.eq_zero_of_le_zero ((a.alone L m).trans_eq z)
    simp [zi]

lemma Ready.ordinary (a : Ready A) (L : List Atom) :
    (∑ i ∈ A.s, (A.reward L i:ℝ)) ≤ (A.n:ℝ)*A.best L := by
  have k := sum_le_card_nsmul A.s (fun i => (A.reward L i:ℝ)) (A.best L:ℝ)
    (fun _ m => Nat.cast_le.mpr (a.alone L m))
  rwa [nsmul_eq_mul] at k

lemma Ready.spendOne (a : Ready A) (m : i ∈ A.s) (L : List Atom) :
    (reserve A.n (A.need i) (A.seen L i) : ℝ) * A.W ≤
    2*(A.n:ℝ)*(A.w i*(A.reward L i:ℝ)) + 2*A.W*(A.reward L i:ℝ) := by
  have e : (reserve A.n (A.need i) (A.seen L i) : ℝ) ≤
      2 * (A.need i:ℝ)*(A.reward L i:ℝ) := by
    exact_mod_cast (reserve_cap (n := A.n) (c := A.seen L i) (a.need_pos m))
  have g := mul_le_mul_of_nonneg_right e a.top.le
  have f := mul_le_mul_of_nonneg_right (a.need_cost m) (Nat.cast_nonneg (α := ℝ) (A.reward L i))
  linarith only [g,f]

lemma Ready.progress (a : Ready A) (p : Opt A x) (L : List Atom) :
    A.energy L ≤ periods A x * A.best L := by
  have q := sum_le_sum (s := A.s) (fun _ h => a.spendOne h L)
  rw [← sum_mul,← Nat.cast_sum,sum_add_distrib,← mul_sum,← mul_sum] at q
  have k := mul_le_mul_of_nonneg_left (a.benefit p L)
    (show (0:ℝ) ≤ 2*A.n from by positivity)
  have v := mul_le_mul_of_nonneg_left (a.ordinary L)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) a.top.le)
  have e : 2*(A.n:ℝ) * (value A x + A.W) ≤ (periods A x:ℝ)*A.W :=
    (div_le_iff₀ a.top).mp (Nat.le_ceil _)
  have d := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (A.best L))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Instance.energy]
  apply le_of_mul_le_mul_right _ a.top
  linarith only [d,v,q,k]

end Points

end GridMW
