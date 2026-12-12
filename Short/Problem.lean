module

public import Short.Model
public import Layer.Model

@[expose] public section

/-! The short-list problem with two kinds of entries. The algorithm forms the
grid of endpoints of the sublist on which it is called. -/
open Classical Finset CutCount
noncomputable section
namespace Short

structure Problem where
  Q : Box
  rect : Rect
  prot : Ids
  w : Layer.Profits
  d : ℕ

structure Valid (B : Problem) (D : PackingGrid.Plane) (U : Ids) (rank : Span → ℕ) : Prop where
  fit : ∀ i ∈ U, (B.rect i).within B.Q
  same : ∀ i ∈ U, ∀ j ∈ U, (B.rect i).meets (B.rect j) ↔ PackingGrid.Meets D i j
  weights : ∀ i ∈ U, (i ∈ B.prot → B.w false i = 0) ∧ (i ∉ B.prot → B.w true i = 0)
  bands : Sweep.Laminar B.d rank ((U ∩ B.prot).image B.rect)

end Short
