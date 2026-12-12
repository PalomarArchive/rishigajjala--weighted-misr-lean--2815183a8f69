import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Weighted independent sets of axis-parallel rectangles

Rishikesh Gajjala, Pramaana Labs

This file contains the definitions and the three statements only.
All sums and conditions refer to a finite set of indices. Different
indices may specify the same closed rectangle, and sides may have length zero.
-/

noncomputable section
open Classical Finset
namespace MWISR

abbrev Point := ℝ × ℝ

structure Seg where
  lo : ℝ
  hi : ℝ
  good : lo ≤ hi

structure Box where
  X : Seg
  Y : Seg

def Seg.Hit (I : Seg) (z : ℝ) : Prop := I.lo ≤ z ∧ z ≤ I.hi
def Box.Hit (S : Box) (p : Point) : Prop := S.X.Hit p.1 ∧ S.Y.Hit p.2
def Box.Meets (S T : Box) : Prop := ∃ p : Point, S.Hit p ∧ T.Hit p

abbrev Family := Finset ℕ
abbrev Rectangles := ℕ → Box
abbrev Values := ℕ → ℝ

/-- The point LP has one unit of capacity at each point in the plane. -/
def Feas (s : Family) (R : Rectangles) (x : Values) : Prop :=
  (∀ i ∈ s, 0 ≤ x i) ∧ ∀ p : Point, (∑ i ∈ s with (R i).Hit p, x i) ≤ 1

/-- All pairwise disjoint subfamilies. A shared boundary point is a conflict. -/
def packings (s : Family) (R : Rectangles) : Finset Family :=
  s.powerset.filter (fun u => ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬(R i).Meets (R j))

/-- Some packing earns at least 1/262144 of any feasible fractional weight. -/
def WeightedGap : Prop :=
  ∀ (s : Family) (R : Rectangles) (c x : Values),
    (∀ i ∈ s, 0 ≤ c i) → Feas s R x →
    ∃ u ∈ packings s R, (∑ i ∈ s, c i * x i) ≤ 262144 * ∑ i ∈ u, c i

/-- Packings of total weight at most 262144 can cover any feasible demand. -/
def FractionalCover : Prop :=
  ∀ (s : Family) (R : Rectangles) (x : Values), Feas s R x →
    ∃ a : Family → ℝ, (∀ u ∈ packings s R, 0 ≤ a u) ∧
      (∑ u ∈ packings s R, a u) ≤ 262144 ∧
      ∀ i ∈ s, x i ≤ ∑ u ∈ packings s R with i ∈ u, a u

/-- A clique bound ω gives a fractional coloring of cost at most 262144 ω. -/
def FractionalColoring : Prop :=
  ∀ (s : Family) (R : Rectangles) (ω : ℕ),
    (∀ u : Family, u ⊆ s →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → (R i).Meets (R j)) → u.card ≤ ω) →
    ∃ a : Family → ℝ, (∀ u ∈ packings s R, 0 ≤ a u) ∧
      (∑ u ∈ packings s R, a u) ≤ 262144 * (ω : ℝ) ∧
      ∀ i ∈ s, 1 ≤ ∑ u ∈ packings s R with i ∈ u, a u

end MWISR
