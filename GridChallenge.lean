module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Rounding rectangles to an anchor grid

All intervals are open in the original coordinates and closed in the
rounded coordinates. The latter are multiplied by four. Each open interval
must have an anchor in its closure. An endpoint may be an anchor itself.
The list of anchors need not be evenly spaced.
-/
open Classical Finset
noncomputable section
namespace PackingGrid

abbrev IDs := Finset ℕ

structure Span where
  lo : ℝ
  hi : ℝ
  positive : lo < hi

def Hit (I : Span) (x : ℝ) : Prop := I.lo < x ∧ x < I.hi
def PublicOrStabbed (G : Finset ℝ) (I : Span) : Prop :=
  ∃ z ∈ G, I.lo ≤ z ∧ z ≤ I.hi

def before (G : Finset ℝ) (x : ℝ) : ℕ := (G.filter (· < x)).card

/-- Coordinates in quarter units. Anchors have indices starting at 0. -/
def lower (G : Finset ℝ) (x : ℝ) : ℤ :=
  4 * (before G x : ℤ) + if x ∈ G then 1 else -2

def upper (G : Finset ℝ) (x : ℝ) : ℤ :=
  4 * (before G x : ℤ) + if x ∈ G then -1 else -2

/-- False selects the horizontal axis, true the vertical one. -/
structure Plane where
  anchor : Bool → Finset ℝ
  rect : ℕ → Bool → Span

def left (D : Plane) (i : ℕ) (a : Bool) : ℤ :=
  lower (D.anchor a) (D.rect i a).lo

def right (D : Plane) (i : ℕ) (a : Bool) : ℤ :=
  upper (D.anchor a) (D.rect i a).hi

def Eligible (D : Plane) (i : ℕ) : Prop :=
  ∀ a, PublicOrStabbed (D.anchor a) (D.rect i a)

def Meets (D : Plane) (i j : ℕ) : Prop :=
  ∀ a, ∃ z, Hit (D.rect i a) z ∧ Hit (D.rect j a) z

def Packed (D : Plane) (I : IDs) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Meets D i j

def Contact (D : Plane) (i j : ℕ) : Prop :=
  ∀ a, left D i a ≤ right D j a ∧ left D j a ≤ right D i a

def InteriorOverlap (D : Plane) (i j : ℕ) : Prop :=
  ∀ a, left D i a < right D j a ∧ left D j a < right D i a

/-- i is on the low side and j on the high side of axis a. -/
def OnSide (D : Plane) (i j : ℕ) (a : Bool) : Prop :=
  right D i a = left D j a ∧
    left D i (!a) < right D j (!a) ∧ left D j (!a) < right D i (!a)

def GridFacts : Prop :=
  (∀ (D : Plane) i, Eligible D i → ∀ a, left D i a < right D i a) ∧
  (∀ (D : Plane) i j, Meets D i j → Contact D i j) ∧
  (∀ (D : Plane) i j, InteriorOverlap D i j → Meets D i j) ∧
  (∀ (D : Plane) i j a, Eligible D i → Eligible D j → OnSide D i j a →
    (¬ Meets D i j ↔ (D.rect i a).hi ≤ (D.rect j a).lo)) ∧
  (∀ (D : Plane) i j a, right D i a = left D j a →
    (D.rect i a).hi ∉ D.anchor a ∧ (D.rect j a).lo ∉ D.anchor a ∧
      before (D.anchor a) (D.rect i a).hi = before (D.anchor a) (D.rect j a).lo) ∧
  (∀ (D : Plane) (I : IDs) (g : ℕ), (∀ a, (D.anchor a).card ≤ g) →
    (∀ i ∈ I, Eligible D i) → Packed D I → I.card ≤ (2 * (g+1))^2)

end PackingGrid
