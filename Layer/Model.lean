module

public import Faces.Challenge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Classical Finset PackingGrid
noncomputable section
namespace Layer

/-- Values on ordinary (false) and protected (true) placements. -/
abbrev Profits := Bool → ℕ → ℕ
abbrev Solver := IDs → Finset IDs

def total (w : Profits) (q : Bool) (I : IDs) := ∑ i ∈ I, w q i

def preserves (w : Profits) (f : ℝ) (I J : IDs) : Prop :=
  f * (total w false I : ℝ) ≤ total w false J ∧ total w true I ≤ total w true J

structure Input (D : Plane) (U : IDs) (w : Profits) (g J : ℕ) : Prop where
  grid : ∀ a, (D.anchor a).card ≤ g
  eligible : ∀ i ∈ U, Eligible D i
  bound : ∀ i ∈ U, ∀ q, w q i ≤ J

structure ShortLists (D : Plane) (U : IDs) (w : Profits) (θ : ℝ) (f : Solver) : Prop where
  legal : ∀ S ⊆ U, ∀ I ∈ f S, I ⊆ S ∧ Packed D I
  works : ∀ S ⊆ U, ∀ I ⊆ S, Packed D I →
    ∃ Y ∈ f S, preserves w (1-θ) I Y

structure Output (D : Plane) (U : IDs) (w : Profits) (t i : ℕ)
    (θ : ℝ) (L : Finset IDs) : Prop where
  legal : ∀ Y ∈ L, Y ⊆ U ∧ Packed D Y
  works : ∀ I ⊆ U, Packed D I → I.card ≤ 2^i →
    ∀ rank, Net.Ranking (Contact D) I rank t →
    ∃ Y ∈ L, preserves w ((1-θ)^(i+1)) I Y

end Layer
