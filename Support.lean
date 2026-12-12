module

public import CutGeometry

@[expose] public section

/-! Data of one box in which horizontal cuts are made. -/
noncomputable section
open Classical Finset
namespace CutCount

structure HSupport where
  box : Box
  lines : Finset ℝ
  members : Finset ℕ
  anchor : Finset ℝ
  cap : ℝ

def HSupport.marks (P : HSupport) (R : Box) : Prop :=
  R.within P.box ∧ ∃ y ∈ P.lines, R.Y.hit y

end CutCount
