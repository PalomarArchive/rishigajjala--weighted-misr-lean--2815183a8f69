module

public import Std

@[expose] public section

/-! Arithmetic of the rail amplification. All estimates are cross-multiplied
natural-number inequalities. The only geometric inputs of the final theorem
are one amplification step and the restriction bound for padding. -/
namespace AxisParallelGuillotineCuts.Guillotine.Iteration

def parameter (n : Nat) : Nat := 32 * (n + 1)

def bands (n k : Nat) : Nat := (parameter n) ^ k

def nextSize (n k : Nat) : Nat := bands n k * (2 * n + k)

/-- The upper bound is the cross-multiplied form of the manuscript's rational bound. -/
structure Step (n k n' k' : Nat) : Prop where
  size_eq : n' = nextSize n k
  lower : 2 * bands n k * k ≤ k'
  upper : parameter n * k' ≤ 2 * bands n k * k * parameter n + 8 * bands n k * k

/-- Convert the natural-number floor-division upper bound to the
cross-multiplied interface used by the iteration proof. -/
theorem Step.of_floor_bounds {n k n' k' : Nat}
    (hs : n' = nextSize n k) (hl : 2 * bands n k * k ≤ k')
    (hu : k' ≤ 2 * bands n k * k + (8 * bands n k * k) / parameter n) :
    Step n k n' k' := by
  refine ⟨hs, hl, ?_⟩
  have h1 := Nat.mul_le_mul_right (parameter n) hu
  have h2 := Nat.div_mul_le_self (8 * bands n k * k) (parameter n)
  rw [Nat.add_mul] at h1
  calc
    parameter n * k' = k' * parameter n := Nat.mul_comm ..
    _ ≤ _ := Nat.le_trans h1 (Nat.add_le_add_left h2 _)

theorem parameter_pos (n : Nat) : 0 < parameter n := by unfold parameter; omega

theorem bands_pos (n k : Nat) : 0 < bands n k := Nat.pow_pos (parameter_pos n)

/-- One step preserves the inductive density bound and increases its denominator. -/
theorem ratio_step {n k n' k' t : Nat} (h : Step n k n' k') (hk : 0 < k)
    (hr : (t + 4) * k ≤ 4 * n) : (t + 5) * k' ≤ 4 * n' := by
  let C := parameter n
  let N := bands n k
  have hc : 0 < C := parameter_pos n
  have ht0 : t + 4 ≤ (t + 4) * k := by
    simpa using Nat.mul_le_mul_left (t + 4) (show 1 ≤ k from hk)
  have ht : 4 * (t + 5) ≤ C := by dsimp [C, parameter]; omega
  have h1 := Nat.mul_le_mul_left (2 * C * N) hr
  have h2 := Nat.mul_le_mul_left (2 * N * k) ht
  have h3 := Nat.mul_le_mul_left (t + 5) h.upper
  apply Nat.le_of_mul_le_mul_left (c := C) _ hc
  rw [h.size_eq]
  change C * ((t + 5) * k') ≤ C * (4 * (N * (2 * n + k)))
  change (t + 5) * (C * k') ≤ (t + 5) * (2 * N * k * C + 8 * N * k) at h3
  grind

theorem size_strict {n k n' k' : Nat} (h : Step n k n' k') (hk : 0 < k) :
    n < n' := by
  have hp := bands_pos n k
  have hx := Nat.mul_le_mul_right (2 * n + k) (show 1 ≤ bands n k from hp)
  rw [h.size_eq]
  unfold nextSize
  simp only [Nat.one_mul] at hx
  omega

theorem rank_pos {n k n' k' : Nat} (h : Step n k n' k') (hk : 0 < k) :
    0 < k' := by
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) (bands_pos n k)) hk) h.lower

/-- The height-h binary exponential tower, starting at one. -/
def tower : Nat → Nat
  | 0 => 1
  | h + 1 => 2 ^ tower h

private theorem linear_le_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem tower_step (h : Nat) : tower h < tower (h + 1) := linear_le_pow (tower h)

theorem tower_mono {a b : Nat} (hab : a ≤ b) : tower a ≤ tower b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (tower_step _))

private theorem self_le_tower (n : Nat) : n ≤ tower n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (tower_step n)

/-- Compute the least witnessing height up to the given fuel, returning the
fuel when no height suffices. -/
def firstHeight (n : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => if n ≤ tower h then firstHeight n h else h + 1

/-- Discrete log star, the least height of a binary tower reaching n. -/
def logStar (n : Nat) : Nat := firstHeight n n

private theorem firstHeight_spec (n h : Nat) (hle : n ≤ tower h) :
    n ≤ tower (firstHeight n h) := by
  induction h with
  | zero => exact hle
  | succ h ih =>
    simp only [firstHeight]
    split <;> rename_i hn
    · exact ih hn
    · exact hle

theorem le_tower_logStar (n : Nat) : n ≤ tower (logStar n) :=
  firstHeight_spec n n (self_le_tower n)

private theorem firstHeight_min (n h j : Nat) (hj : n ≤ tower j) :
    firstHeight n h ≤ j := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    simp only [firstHeight]
    split <;> rename_i hn
    · exact ih
    · have : ¬j ≤ h := fun hjh => hn (Nat.le_trans hj (tower_mono hjh))
      omega

theorem logStar_le_of_le_tower {n h : Nat} (hw : n ≤ tower h) : logStar n ≤ h :=
  firstHeight_min n n h hw

theorem logStar_le_iff {n h : Nat} : logStar n ≤ h ↔ n ≤ tower h :=
  ⟨fun hs => Nat.le_trans (le_tower_logStar n) (tower_mono hs), logStar_le_of_le_tower⟩

private theorem exponent_le_pow {b : Nat} (hb : 8 ≤ b) :
    (b + 5) * b + (b + 2) ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 8 + (d + 1) = (8 + d) + 1 by omega, Nat.pow_succ]
    grind

/-- A uniform double-exponential envelope when the ambient size bound is at least 8. -/
theorem nextSize_le_doublePow {n k b : Nat} (hkn : k ≤ n) (hnb : n ≤ b) (hb : 8 ≤ b) :
    nextSize n k ≤ 2 ^ (2 ^ b) := by
  have hbase : parameter n ≤ 2 ^ (b + 5) := by
    unfold parameter
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul_left 32 (linear_le_pow b)
    grind
  have hr : 2 * n + k ≤ 2 ^ (b + 2) := by
    rw [Nat.pow_add]
    have h := linear_le_pow b
    grind
  have hk := Nat.pow_le_pow_left hbase k
  have hp := Nat.pow_le_pow_right (n := 2 ^ (b + 5))
    (Nat.pow_pos (by decide)) (Nat.le_trans hkn hnb)
  calc
    nextSize n k ≤ (2 ^ (b + 5)) ^ b * 2 ^ (b + 2) :=
      Nat.mul_le_mul (Nat.le_trans hk hp) hr
    _ = 2 ^ ((b + 5) * b + (b + 2)) := by rw [Nat.pow_add 2 ((b + 5) * b) (b + 2), Nat.pow_mul]
    _ ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by decide) (exponent_le_pow hb)

/-- A sequence specified only by the counts and optima of its successive stages. -/
structure Run where
  size : Nat → Nat
  rank : Nat → Nat
  size_zero : size 0 = 1
  rank_zero : rank 0 = 1
  rank_le_size : ∀ t, rank t ≤ size t
  transition : ∀ t, Step (size t) (rank t) (size (t+1)) (rank (t+1))

namespace Run

theorem rank_positive (r : Run) (t : Nat) : 0 < r.rank t := by
  induction t with
  | zero => rw [r.rank_zero]; decide
  | succ t ih => exact rank_pos (r.transition t) ih

theorem size_positive (r : Run) (t : Nat) : 0 < r.size t :=
  Nat.lt_of_lt_of_le (r.rank_positive t) (r.rank_le_size t)

theorem size_increases (r : Run) (t : Nat) : r.size t < r.size (t + 1) :=
  size_strict (r.transition t) (r.rank_positive t)

/-- Cross-multiplied form of the stage-wise bound g(F_t)/|F_t| ≤ 4/(t+4). -/
theorem density (r : Run) (t : Nat) : (t + 4) * r.rank t ≤ 4 * r.size t := by
  induction t with
  | zero => rw [r.rank_zero, r.size_zero]; decide
  | succ t ih => exact ratio_step (r.transition t) (r.rank_positive t) ih

/-- The fractions eventually fall strictly below any positive reciprocal. -/
theorem vanishing (r : Run) (q : Nat) : ∀ t, 4 * q ≤ t → q * r.rank t < r.size t := by
  intro t ht
  have h := Nat.mul_le_mul_right (r.rank t) (show 4 * q + 4 ≤ t + 4 by omega)
  have hd := r.density t
  have hp := r.rank_positive t
  grind

theorem size_le_tower (r : Run) (t : Nat) : r.size t ≤ tower (2 * t + 3) := by
  induction t with
  | zero => rw [r.size_zero]; decide
  | succ t ih =>
    have hlevel : 3 ≤ 2 * t + 3 := by omega
    have hb : 8 ≤ tower (2 * t + 3) :=
      Nat.le_trans (show 8 ≤ tower 3 by decide) (tower_mono hlevel)
    rw [(r.transition t).size_eq, show 2 * (t + 1) + 3 = (2 * t + 3) + 1 + 1 by omega]
    exact nextSize_le_doublePow (r.rank_le_size t) ih hb

theorem bracket (r : Run) {n : Nat} (hn : 0 < n) :
    ∃ t, r.size t ≤ n ∧ n < r.size (t+1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hn)
  subst n
  clear hn
  induction d with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [r.size_zero]; decide
    · simpa only [r.size_zero] using r.size_increases 0
  | succ d ih =>
    obtain ⟨t, hsmall, hbig⟩ := ih
    by_cases hnext : 1 + (d + 1) < r.size (t + 1)
    · exact ⟨t, by omega, hnext⟩
    · exact ⟨t+1, by omega, by have := r.size_increases (t+1); omega⟩

end Run

/-- The rank of floor(n/s) full copies and at most one partial copy. -/
theorem padding_density {n s k u t : Nat} (hsn : s ≤ n)
    (hd : (t+4)*k ≤ 4*s) (hu : u ≤ (n / s + 1) * k) :
    (t+4)*u ≤ 8*n := by
  have hq := Nat.div_mul_le_self n s
  have hc : (n / s + 1)*s ≤ 2*n := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 := Nat.mul_le_mul_left (n / s + 1) hd
  have h2 := Nat.mul_le_mul_left (t+4) hu
  grind

/-- The all-size big-O estimate with an explicit constant for the binary log-star.
The premise is the geometric operation of padding one stage by translated copies. -/
theorem all_sizes (r : Run) {α : Type u} (size rank : α → Nat)
    (pad : ∀ t n, r.size t ≤ n → ∃ A, size A = n ∧
      rank A ≤ (n / r.size t + 1) * r.rank t) {n : Nat} (hn : 0 < n) :
    ∃ A, size A = n ∧ (1 + logStar n) * rank A ≤ 16 * n := by
  obtain ⟨t, hlo, hhi⟩ := r.bracket hn
  obtain ⟨A, ha, hu⟩ := pad t n hlo
  have hlog := logStar_le_of_le_tower (Nat.le_trans (Nat.le_of_lt hhi) (r.size_le_tower (t+1)))
  have hh := padding_density hlo (r.density t) hu
  have hcoef : 1 + logStar n ≤ 2 * (t+4) := by omega
  have hc := Nat.mul_le_mul_right (rank A) hcoef
  exact ⟨A, ha, by grind⟩

/-- Construct an infinite geometric family sequence by repeatedly applying a
single existential amplification lemma. No infinite sequence is a premise. -/
theorem realize_run {α : Type u} (size rank : α → Nat) (seed : α)
    (hsize : size seed = 1) (hrank : rank seed = 1)
    (proper : ∀ A, rank A ≤ size A)
    (amplify : ∀ A, 0 < rank A → ∃ A', Step (size A) (rank A) (size A') (rank A')) :
    ∃ (family : Nat → α) (r : Run), (∀ t, r.size t = size (family t)) ∧
      (∀ t, r.rank t = rank (family t)) := by
  classical
  let State := {A : α // 0 < rank A}
  let next (z : State) : State :=
    ⟨(amplify z.1 z.2).choose, rank_pos (amplify z.1 z.2).choose_spec z.2⟩
  let staged : Nat → State :=
    Nat.rec ⟨seed, by rw [hrank]; decide⟩ (fun _ z => next z)
  let family (t : Nat) : α := (staged t).1
  let run : Run := {
    size := fun t => size (family t)
    rank := fun t => rank (family t)
    size_zero := hsize
    rank_zero := hrank
    rank_le_size := fun t => proper (family t)
    transition := fun t => (amplify (staged t).1 (staged t).2).choose_spec }
  exact ⟨family, run, fun _ => rfl, fun _ => rfl⟩

/-- Conditional only on the geometric single-step and padding constructions. -/
theorem iteration_and_padding {α : Type u} (size rank : α → Nat) (seed : α)
    (hsize : size seed = 1) (hrank : rank seed = 1)
    (proper : ∀ A, rank A ≤ size A)
    (amplify : ∀ A, 0 < rank A → ∃ A', Step (size A) (rank A) (size A') (rank A'))
    (pad : ∀ (A : α) (n : Nat), 0 < size A → size A ≤ n →
      ∃ B, size B = n ∧ rank B ≤ (n / size A + 1) * rank A) :
    (∃ F : Nat → α, (∀ t, (t+4) * rank (F t) ≤ 4 * size (F t)) ∧
      (∀ q t, 4*q ≤ t → q * rank (F t) < size (F t))) ∧
    (∀ n, 0 < n → ∃ A, size A = n ∧ (1 + logStar n) * rank A ≤ 16*n) := by
  obtain ⟨F, r, hs, hk⟩ := realize_run size rank seed hsize hrank proper amplify
  constructor
  · exact ⟨F, fun t => by simpa [hs, hk] using r.density t,
      fun q t ht => by simpa [hs, hk] using r.vanishing q t ht⟩
  · intro n hn
    apply all_sizes r size rank _ hn
    intro t m htm
    simpa only [hs, hk] using pad (F t) m (by simpa [hs] using r.size_positive t)
      (by simpa [hs] using htm)

end AxisParallelGuillotineCuts.Guillotine.Iteration
