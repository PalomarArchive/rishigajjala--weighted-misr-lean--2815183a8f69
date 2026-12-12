import AxisParallelGuillotineCuts.Analysis.Geometry.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AxisParallelGuillotineCuts.Guillotine.Staircase
open AxisParallelGuillotineCuts.Guillotine
noncomputable section

def axis (i : ℕ) : ℝ := (i : ℝ) + 1/2
def bottom (i : ℕ) : ℝ := -(i : ℝ)-2
def top (N i : ℕ) : ℝ := (N : ℝ)-(i : ℝ)
def upper (N : ℕ) (i : Fin N) : Box where
  left := axis i
  right := 3*(N:ℝ)
  bot := top N i - 3/5
  top := top N i - 2/5
  width_pos := by
    have : (i:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast i.isLt
    unfold axis; first | positivity | linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) i.val]
  height_pos := by linarith
def lower (N : ℕ) (i : Fin N) : Box where
  left := -2*(N:ℝ)
  right := axis i
  bot := bottom i - 3/5
  top := bottom i - 2/5
  width_pos := by unfold axis; first | positivity | linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) i.val]
  height_pos := by linarith

def blue (N k : ℕ) (i : Fin N) (j : Fin k) : Box where
  left := (i:ℝ)+(j:ℝ)/(20*((k:ℝ)+1))
  right := (i:ℝ)+((j:ℝ)+1/2)/(20*((k:ℝ)+1))
  bot := bottom i
  top := top N i
  width_pos := by
    apply add_lt_add_right
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  height_pos := by unfold bottom top; first | positivity | linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) i.val]

theorem blue_bounds {N k : ℕ} (i : Fin N) (j : Fin k) :
    (i:ℝ)-1/10 < (blue N k i j).left ∧ (blue N k i j).right < (i:ℝ)+1/10 := by
  have h : (j:ℝ) < (k:ℝ) := by exact_mod_cast j.isLt
  have hn : 0 ≤ (j:ℝ) := by positivity
  have hk : 0 < 20*((k:ℝ)+1) := by positivity
  constructor
  · change (i:ℝ)-1/10 < (i:ℝ)+(j:ℝ)/_
    have := div_nonneg hn hk.le
    linarith
  · change (i:ℝ)+((j:ℝ)+1/2)/_ < (i:ℝ)+1/10
    apply add_lt_add_right
    apply (div_lt_iff₀ hk).mpr
    linarith

theorem blue_lex {N k : ℕ} {i h : Fin N} {j l : Fin k} (lex : i < h ∨ i = h ∧ j < l) :
    (blue N k i j).right < (blue N k h l).left := by
  rcases lex with less | ⟨rfl, less⟩
  · have span : (i:ℝ)+1 ≤ (h:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt less)
    linarith [(blue_bounds i j).2,(blue_bounds h l).1]
  · change (i:ℝ)+((j:ℝ)+1/2)/_ < (i:ℝ)+(l:ℝ)/_
    have span : (j:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt less)
    apply add_lt_add_right
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem blue_disjoint {N k : ℕ} {i h : Fin N} {j l : Fin k}
    (neq : (i,j) ≠ (h,l)) : DisjointBoxes (blue N k i j) (blue N k h l) := by
  rcases lt_trichotomy i h with a|a|a
  · exact Or.inl (blue_lex (Or.inl a))
  · subst h
    rcases lt_trichotomy j l with b|b|b
    · exact Or.inl (blue_lex (Or.inr ⟨rfl,b⟩))
    · subst l; exact (neq rfl).elim
    · exact Or.inr (Or.inl (blue_lex (Or.inr ⟨rfl,b⟩)))
  · exact Or.inr (Or.inl (blue_lex (Or.inl a)))

def host {N : ℕ} (s : Bool) (i : Fin N) : Box := if s then upper N i else lower N i

theorem host_blue {N k : ℕ} (s : Bool) (h i : Fin N) (j : Fin k) :
    DisjointBoxes (host s h) (blue N k i j) := by
  have bounds := blue_bounds i j
  cases s with
  | false =>
    simp only [host, Bool.false_eq_true, if_false]
    by_cases ih : i ≤ h
    · right; right; left
      have le : (i:ℝ) ≤ (h:ℝ) := by exact_mod_cast ih
      change -(h:ℝ)-2-2/5 < -(i:ℝ)-2
      linarith
    · left
      have le : (h:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge ih)
      change (h:ℝ)+1/2 < _
      linarith [bounds.1]
  | true =>
    simp only [host, if_true]
    by_cases ih : i ≤ h
    · right; left
      have le : (i:ℝ) ≤ (h:ℝ) := by exact_mod_cast ih
      change _ < (h:ℝ)+1/2
      linarith [bounds.2]
    · right; right; right
      have le : (h:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge ih)
      change (N:ℝ)-(i:ℝ) < (N:ℝ)-(h:ℝ)-3/5
      linarith

theorem host_heights {N : ℕ} {s t : Bool} {i h : Fin N}
    (neq : (s,i) ≠ (t,h)) :
    (host s i).top < (host t h).bot ∨ (host t h).top < (host s i).bot := by
  have pi : (i:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast i.isLt
  have ph : (h:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast h.isLt
  have ni : (0:ℝ) ≤ (i:ℝ) := by positivity
  have nh : (0:ℝ) ≤ (h:ℝ) := by positivity
  cases s <;> cases t
  all_goals simp only [host, Bool.false_eq_true, if_false, if_true, upper, lower, top, bottom]
  all_goals first | (left; linarith) | (right; linarith) | skip
  all_goals
    rcases lt_trichotomy i h with ih|eq|hi
    · have le : (i:ℝ)+1 ≤ (h:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ih)
      right; linarith
    · exact (neq (by rw [eq])).elim
    · have le : (h:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
      left; linarith

end
end AxisParallelGuillotineCuts.Guillotine.Staircase
