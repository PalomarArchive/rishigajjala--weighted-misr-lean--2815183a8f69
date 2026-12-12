module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Geometry of the comparison packing

All sets of labels and boxes are finite. Weights and coordinates
are real. Intervals and rectangles are open.
-/

noncomputable section
open Classical Finset
namespace CutCount

structure Span where
  lo : ℝ
  hi : ℝ
  proper : lo < hi

def Span.hit (J : Span) (x : ℝ) := J.lo < x ∧ x < J.hi
def Span.within (I J : Span) := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

structure Box where
  X : Span
  Y : Span

def Box.hit (R : Box) (x y : ℝ) := R.X.hit x ∧ R.Y.hit y
def Box.meets (R S : Box) := ∃ x y, R.hit x y ∧ S.hit x y
def Box.within (R S : Box) := R.X.within S.X ∧ R.Y.within S.Y
def Box.turn (R : Box) : Box := ⟨R.Y, R.X⟩

/-- The original packing and the subset of rectangles cut in both orders.
Each such rectangle i contains the intersection (x i, y i) of its two cuts. -/
structure Scene where
  family : Finset ℕ
  rect : ℕ → Box
  w : ℕ → ℝ
  events : Finset ℕ
  x : ℕ → ℝ
  y : ℕ → ℝ

def Scene.turn (S : Scene) : Scene :=
  { S with rect := fun i => (S.rect i).turn, x := S.y, y := S.x }

structure Packing (S : Scene) : Prop where
  nonneg : ∀ i ∈ S.family, 0 ≤ S.w i
  unique : ∀ i ∈ S.family, ∀ j ∈ S.family, ∀ x y,
    (S.rect i).hit x y → (S.rect j).hit x y → i = j
  sub : S.events ⊆ S.family
  point : ∀ i ∈ S.events, (S.rect i).hit (S.x i) (S.y i)

end CutCount
