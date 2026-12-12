module

public import MWISR.Interface
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! The common sign and tick, and the resulting unscaled selection weights. -/
noncomputable section
open Classical Finset
namespace MWISR

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}

def ticks (L : ℕ) := (univ : Finset Bool) ×ˢ range (8 * 4^L)

def GeoCert.window (G : GeoCert s R m L) (W i : ℕ) (e : Bool) :=
  Finset.Ico (4 * G.pos e i + 2 * W) (4 * G.pos e i + 3 * W)

def GeoCert.z (G : GeoCert s R m L) (a : Shares) (t : Bool × ℕ) (i : ℕ) : ℝ :=
  ∑ W ∈ scales L, if t.2 ∈ G.window W i t.1 then a W i t.1 / (W : ℝ) else 0

def GeoCert.joint (G : GeoCert s R m L) (a : Shares) (W w i j : ℕ) (e : Bool) : ℝ :=
  if (G.window W i e ∩ G.window w j e).Nonempty then
    (a W i e * a w j e) / (max W w : ℕ)
  else 0

end MWISR
