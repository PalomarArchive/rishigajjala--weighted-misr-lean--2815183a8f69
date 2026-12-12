module

public import Upper.Choices
public import Markers.Guarantee

@[expose] public section

/-! Grid and parameter bounds in terms of the original input size. -/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

section
variable (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
  (π : Atom → ℝ) (a : Scale)

lemma build_x_lines : (build s R w π a).gridX.card ≤ 2 + 2*s.card + s.card^2 :=
  line_count s _ _ _ R

lemma build_y_lines : (build s R w π a).gridY.card ≤ 2 + 2*s.card + s.card^2 :=
  line_count s _ _ _ R

theorem build_boxes :
    (build s R w π a).boxes.card ≤ (2 + 2*s.card + s.card^2)^4 :=
  axes_count _ (build_x_lines _ _ _ _ _) (build_y_lines _ _ _ _ _)

theorem build_turn_boxes :
    (build s R w π a).turn.boxes.card ≤ (2 + 2*s.card + s.card^2)^4 :=
  axes_count _ (build_y_lines s R w π a) (build_x_lines s R w π a)

lemma build_atoms : (build s R w π a).cloud.atoms.card ≤ s.card^2 :=
  rows_card s R

end

lemma anchor_parameter (α : ℝ) (n : ℕ) :
    (parameters α n).g ≤ 2 +
      (overhead α + (Nat.clog 2 n + Nat.clog 2 (trials α)))^(32*(trials α+2)) := by
  unfold Scale.g
  rw [← pow_mul]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (scale_log n) _) _

lemma profit_parameter (t : Inner.Task) :
    t.J ≤ t.G * (t.A.scale.D^32)^(t.A.scale.T+1) * trials t.A.scale.α := by
  unfold Inner.Task.J
  rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have e : (t.A.scale.D : ℝ)^32 = t.A.scale.Γ := by
    unfold Scale.Γ Scale.L
    rw [← pow_mul]
  rw [e,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by unfold Scale.Γ Scale.L; positivity)

end GridMW
