module

public import Audit.TwoPlus

@[expose] public section

/-!
A positive control. In contrast with the zero-counter test, the trace in
the repository covers at least every global update of the actual cached
solver and one increment per positive label. We also check that a pass
charges the candidate splits of every box in every weight group.
-/
noncomputable section
namespace Article.Work
open Finset GridMW Growth
open scoped Classical
set_option autoImplicit false

def unitCost (A : Board) :=
  A.scale.D * ∑ Q ∈ A.boxes, (1 + (A.splits Q).card)

lemma pass (A : Board) (B : Trial) : unitCost A ≤ passCharge A B := by
  have e : unitCost A =
      ∑ _j ∈ range A.scale.D, ∑ Q ∈ A.boxes, (1 + (A.splits Q).card) := by
    simp only [unitCost,sum_const,card_range,smul_eq_mul]
  rw [e,passCharge]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.le_add_right _ _

lemma cells (A : Board) : A.scale.D * A.boxes.card ≤ unitCost A := by
  apply Nat.mul_le_mul_left
  have e : A.boxes.card = ∑ _Q ∈ A.boxes, (1:ℕ) := by simp
  rw [e]
  exact sum_le_sum fun _ _ => Nat.le_add_right _ _

lemma global (A : Board) (f : Menu) : (cachedSolve A f).2 ≤ (Trace.solve A).2 := by
  rw [cached_solve_updates,Trace.solve_eq]
  have e : A.scale.T * A.scale.D * (A.boxes.card + A.turn.boxes.card) =
      ∑ _r ∈ range A.scale.T,
        (A.scale.D * A.boxes.card + A.turn.scale.D * A.turn.boxes.card) := by
    simp only [sum_const,card_range,smul_eq_mul]
    change _ = A.scale.T * (A.scale.D * A.boxes.card + A.scale.D * A.turn.boxes.card)
    ring
  rw [e]
  refine le_trans ?_ (Nat.le_add_left (both A) A.cloud.atoms.card)
  exact sum_le_sum fun i _ => Nat.add_le_add
    ((cells A).trans (pass A (A.trial i))) ((cells _).trans (pass A.turn (A.trial i)))

lemma actual (ε : ℝ) (s : MWISR.Family) (R : MWISR.Rectangles) (w : MWISR.Values) :
    (positive s w).card + (MWISR.tables ε s R w).2 ≤ (LineCover.traced ε s R w).2 := by
  unfold MWISR.tables LineCover.traced
  dsimp only
  split
  next h =>
    have m := (LineCover.spec (positive s w) R w).count
    exact Nat.add_le_add (m.symm.le.trans (Nat.le_add_left _ _))
      (global _ (innerMenu MWISR.tabulatedLocal))
  next h =>
    rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- A single exponent works for both intersection conventions. -/
theorem bracket (ε : ℝ) (ep : 0 < ε) :
    ∃ k : ℕ, ∀ s R w,
      ((positive s w).card + (MWISR.tables ε s (MWISR.OpenInput.widened s R) w).2 ≤
          (MWISR.tableEnumeration ε s R w).2 ∧
        (MWISR.tableEnumeration ε s R w).2 ≤ (s.card+2)^k) ∧
      ((positive s w).card + (MWISR.tables ε s (MWISR.OpenInput.shrunk s R) w).2 ≤
          (interiorCounter ε s R w).2 ∧
        (interiorCounter ε s R w).2 ≤ (s.card+2)^k) := by
  obtain ⟨k,h⟩ := LineCover.polynomial ε ep
  exact ⟨k,fun s R w =>
    ⟨⟨actual _ _ _ _,h s (MWISR.OpenInput.widened s R) w⟩,
      ⟨actual _ _ _ _,h s (MWISR.OpenInput.shrunk s R) w⟩⟩⟩

end Article.Work
