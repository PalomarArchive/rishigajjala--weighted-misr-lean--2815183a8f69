module

public import RectangleModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.ByContra

@[expose] public section

/-!
Shared definitions for the proof. See Challenge.lean for the geometric model.
Rectangles are indexed by a finite set of natural numbers. Repetitions
and zero side lengths are allowed. Boundary contacts count as intersections.
-/
noncomputable section
open Classical Finset
namespace MWISR

def Seg.Spans (I J : Seg) : Prop := I.lo < J.lo ∧ J.hi < I.hi
def Seg.EndIn (I J : Seg) : Prop := J.Hit I.lo ∨ J.Hit I.hi
def Box.Inside (S T : Box) : Prop := ∀ p : Point, S.Hit p → T.Hit p
def Box.VCross (S T : Box) : Prop := S.Y.Spans T.Y ∧ T.X.Spans S.X

abbrev Mass := ℕ → ℕ

def scales (L : ℕ) : Finset ℕ := (range (L+1)).image fun k : ℕ => 4^k

def DepthAtMost (s : Family) (R : Rectangles) (m : Mass) (N : ℕ) : Prop :=
  ∀ p : Point, (∑ i ∈ s with (R i).Hit p, m i) ≤ N

def Nested (s : Family) (R : Rectangles) (m : Mass) (c : Values) : Prop :=
  ∀ i ∈ s, ∀ u : Family, u ⊆ s → (∀ j ∈ u, (R j).Inside (R i)) →
    ∀ h : ℕ, DepthAtMost u R m h → (∑ j ∈ u, (m j : ℝ) * c j) ≤ (h : ℝ) * c i

structure GeoCert (s : Family) (R : Rectangles) (m : Mass) (L : ℕ) where
  label : ℕ → ℕ
  removal : ℕ → ℕ
  mark : ℕ → ℝ
  label_lt : ∀ i ∈ s, label i < 4^L
  removal_mem : ∀ i ∈ s, removal i ∈ scales L
  mark_hit : ∀ i ∈ s, (R i).Y.Hit (mark i)
  inc : ∀ i ∈ s, ∀ j ∈ s, (R i).VCross (R j) → label i < label j
  depth : ∀ W ∈ scales L, ∀ z : ℕ, ∀ p : Point,
    (∑ i ∈ s with removal i ≤ W ∧ z ≤ label i ∧ label i ≤ z+2*W ∧ (R i).Hit p,
      m i) ≤ 64*W
  base : ∀ W ∈ scales L, ∀ j ∈ s, removal j ≤ W →
    (∑ i ∈ s with removal i = W ∧ (R i).VCross (R j) ∧
           label i < label j ∧ label j < label i + W ∧ ¬(R j).Y.Hit (mark i),
      m i) ≤ 256*W

def edges (s : Family) (R : Rectangles) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ (R ij.1).Meets (R ij.2)

def gain (s : Family) (c z : Values) : ℝ := ∑ i ∈ s, c i * z i

def loss (s : Family) (R : Rectangles) (c z : Values) : ℝ :=
  ∑ ij ∈ edges s R, min (c ij.1) (c ij.2) * (z ij.1 * z ij.2)

def TargetBound : Prop :=
  ∀ (s : Family) (R : Rectangles) (m : Mass) (c : Values) (L : ℕ),
    (∀ i ∈ s, 0 ≤ c i) → (∀ i ∈ s, 0 < m i) →
    DepthAtMost s R m (4^L) → Nested s R m c →
    ∃ z : Values, (∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) ∧
      (∑ i ∈ s, (m i : ℝ)*c i) ≤ 131072 * (4:ℝ)^L * (gain s c z - loss s R c z)

end MWISR
