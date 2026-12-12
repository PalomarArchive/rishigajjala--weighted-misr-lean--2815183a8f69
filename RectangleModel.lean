module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Weighted maximum independent set of rectangles

This file contains the definitions and statements only. It imports no
project proofs. The algorithms in the statements are parameters.
Check.lean checks each theorem with the specified algorithm substituted.
See GuillotineStatement.lean for the geometric and slicing results.

A family is a finite set of indices. Distinct indices can denote identical
rectangles. Closed rectangles can have zero width or height. The version
for open interiors, below, assumes positive area.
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

/- The two approximation guarantees. -/

abbrev Algorithm := ℝ → Family → Rectangles → Values → Family

/-- Feasibility and the approximation guarantee for a specified algorithm. -/
def Approximation (solve : Algorithm) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (s : Family) (R : Rectangles) (w : Values),
    (∀ i ∈ s, 0 ≤ w i) →
    solve ε s R w ∈ packings s R ∧
    ∀ I ∈ packings s R, (∑ i ∈ I, w i) / (2+ε) ≤ ∑ i ∈ solve ε s R w, w i

abbrev LPAlgorithm := Family → Rectangles → Values → Family

/-- The LP procedure computes its own optimum. The output competes
with every feasible fractional vector, including the LP optimum. -/
def LPApproximation (solve : LPAlgorithm) : Prop :=
  ∀ (s : Family) (R : Rectangles) (w : Values),
    (∀ i ∈ s, 0 ≤ w i) →
    solve s R w ∈ packings s R ∧
    ∀ x, Feas s R x → (∑ i ∈ s, w i * x i) ≤ 262144 * ∑ i ∈ solve s R w, w i

/- The integrality gap and fractional coloring. -/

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

/- The variant in which a shared boundary alone is allowed. -/

def Box.PositiveArea (B : Box) : Prop :=
  B.X.lo < B.X.hi ∧ B.Y.lo < B.Y.hi

def Seg.InteriorHit (I : Seg) (x : ℝ) : Prop := I.lo < x ∧ x < I.hi

def Box.InteriorHit (B : Box) (p : Point) : Prop :=
  B.X.InteriorHit p.1 ∧ B.Y.InteriorHit p.2

def Box.InteriorMeets (B C : Box) : Prop :=
  ∃ p : Point, B.InteriorHit p ∧ C.InteriorHit p

def interiorPackings (s : Family) (R : Rectangles) : Finset Family :=
  s.powerset.filter (fun u => ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬(R i).InteriorMeets (R j))

def InteriorFeas (s : Family) (R : Rectangles) (x : Values) : Prop :=
  (∀ i ∈ s, 0 ≤ x i) ∧ ∀ p : Point, (∑ i ∈ s with (R i).InteriorHit p, x i) ≤ 1

def InteriorApproximation (f : Algorithm) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (s : Family) (R : Rectangles) (w : Values),
    (∀ i ∈ s, (R i).PositiveArea) → (∀ i ∈ s, 0 ≤ w i) →
    f ε s R w ∈ interiorPackings s R ∧
    ∀ I ∈ interiorPackings s R, (∑ i ∈ I, w i) / (2+ε) ≤ ∑ i ∈ f ε s R w, w i

def InteriorLPApproximation (f : LPAlgorithm) : Prop :=
  ∀ (s : Family) (R : Rectangles) (w : Values),
    (∀ i ∈ s, (R i).PositiveArea) → (∀ i ∈ s, 0 ≤ w i) →
    f s R w ∈ interiorPackings s R ∧
    ∀ x, InteriorFeas s R x → (∑ i ∈ s, w i * x i) ≤ 262144 * ∑ i ∈ f s R w, w i

/- Counts of specified finite objects, defined in Growth and Counting.
The following statement concerns those counts, not machine running time. -/

abbrev Instrumented := ℝ → Family → Rectangles → Values → Family × ℕ

def Enumeration (solve : Algorithm) (run : Instrumented) : Prop :=
  (∀ ε s R w, (run ε s R w).1 = solve ε s R w) ∧
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ (s : Family) (R : Rectangles) (w : Values),
    (run ε s R w).2 ≤ (s.card + 2)^k

end MWISR
