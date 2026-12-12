module

public import Bands.Core

@[expose] public section

/-! Rectangular faces for the separator. All regions have open interiors. -/
open Classical Finset CutCount Bands
noncomputable section
namespace Sweep

structure Laminar (d : ℕ) (rank : Span → ℕ) (P : Finset Box) : Prop where
  levels : ∀ R ∈ P, 0 < rank R.Y ∧ rank R.Y ≤ d
  nested : ∀ R ∈ P, ∀ T ∈ P, Overlap R.Y T.Y → R.Y.within T.Y ∨ T.Y.within R.Y
  strict : ∀ R ∈ P, ∀ T ∈ P, R.Y.within T.Y → R.Y ≠ T.Y → rank R.Y < rank T.Y

structure Tiling (gx gy : Finset ℝ) (Q : Box) (S P F : Finset Box) : Prop where
  pieces : Pieces Q F
  grid : ∀ R ∈ F, OnGrid gx gy R
  sampled : S ⊆ F
  protectedFit : ∀ R ∈ P, ∃ T ∈ F, R.within T
  dense : ∀ R : Box, R.within Q → ∃ T ∈ F, R.meets T

def SweepTheorem : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (gx gy : Finset ℝ) (Q : Box) (S P : Finset Box) (rank : Span → ℕ),
      OnGrid gx gy Q → (∀ R ∈ S ∪ P, OnGrid gx gy R) →
      Pieces Q (S ∪ P) → Disjoint S P → Laminar d rank P →
      ∃ F : Finset Box, Tiling gx gy Q S P F ∧ F.card ≤ K * (S.card + 1)

end Sweep
