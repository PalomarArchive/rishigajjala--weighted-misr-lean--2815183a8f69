module

public import Guillotine.Palette

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

/-! A direct induction on binary towers. The invariant allows a
quadratic number of row members in the current tower, so one round
removes a full level. -/
open Paint

def cap (t : ℕ) := 512 * (tower t + 10)^2

lemma cap_ge (t : ℕ) : tower t ≤ cap t := by
  have e : tower t + 10 ≤ (tower t + 10)^2 := by
    simpa using Nat.pow_le_pow_right (show 0 < tower t + 10 by omega) (show 1 ≤ 2 by decide)
  unfold cap
  omega

lemma height_step (t : ℕ) : hgt (cap (t+1)) ≤ 2*tower t + 19 := by
  let m := tower t
  have a : 2^m + 10 ≤ 2^(m+4) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n := m)
    omega
  have b : 2 * cap (t+1) ≤ 2^(2*m+18) := by
    change 2 * (512 * (2^m + 10)^2) ≤ _
    calc
      _ ≤ 2 * (512 * (2^(m+4))^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _))
      _ = 2^10 * 2^((m+4)*2) := by rw [← pow_mul]; ring
      _ = 2^(2*m+18) := by rw [← pow_add]; congr 1; omega
  exact (Nat.size_le_size b).trans (by rw [Nat.size_pow])

lemma one_level (t : ℕ) : defer (cap (t+1)) ≤ cap t := by
  have h : hgt (cap (t+1)) + 1 ≤ 2 * (tower t + 10) := by
    have := height_step t
    omega
  unfold defer width
  calc
    _ ≤ 4 * (20 * (2 * (tower t + 10))) * (2 * (tower t + 10)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ h)) h) 1
    _ = 320 * (tower t + 10)^2 + 1 := by ring
    _ ≤ cap t := by
      have p : 0 < (tower t + 10)^2 := Nat.pow_pos (by omega)
      unfold cap
      omega

theorem forest_cost (t : ℕ) (S : Finset Rect) (h : Rows (cap t) S) :
    Colorable (25*cap 0 + 20*t) S := by
  induction t generalizing S with
  | zero =>
    rw [Nat.mul_zero,add_zero]
    exact h.numbered
  | succ t ih =>
    rw [show 25*cap 0+20*(t+1) = 20+(25*cap 0 + 20*t) by omega]
    exact h.round fun T r => ih T (r.enlarge (one_level t))

theorem four_cost (t : ℕ) (S : Finset Rect) (h : Packing S) (u : S.card ≤ tower t) :
    Colorable (4 * (25*cap 0 + 20*t)) S := by
  obtain ⟨f,c,all⟩ := forests S h
  apply Colorable.group (u := f) _ all
  intro i
  refine ⟨(c i).1,?_⟩
  rcases (c i).2 with x|x
  · exact forest_cost t _ (x.enlarge (u.trans (cap_ge t)))
  · exact (forest_cost t _ (x.enlarge (u.trans (cap_ge t)))).turn

theorem coloring : ColoringTheorem := by
  refine ⟨4*(25*cap 0 + 20),by omega,?_⟩
  intro t S h u
  apply (four_cost t S h u).raise
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by
    rw [Nat.mul_succ,add_mul]
    omega)

end Guillotine
