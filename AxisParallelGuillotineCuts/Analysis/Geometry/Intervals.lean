module

public import AxisParallelGuillotineCuts.Analysis.Geometry.Guillotine
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine

/-- A nondegenerate closed interval; a cut hits its interior. -/
structure PriceInterval where
  lo : ℝ
  hi : ℝ
  pos : lo < hi

def PriceInterval.InStrip (J : PriceInterval) (a b : ℝ) : Prop :=
  a ≤ J.lo ∧ J.hi ≤ b

def PriceInterval.Hit (J : PriceInterval) (x : ℝ) : Prop :=
  J.lo < x ∧ x < J.hi


noncomputable section
open Classical

/-- Rectangles wholly contained in a closed vertical strip. -/
def stripFamily (F : Finset Box) (a b : ℝ) : Finset Box :=
  F.filter (fun r => a ≤ r.left ∧ r.right ≤ b)

/-- The data needed to transport the price intervals into a rail copy. -/
structure PriceCertificate (F : Finset Box) where
  interval : Fin (g F) → PriceInterval
  ordered : ∀ i j, i < j → (interval i).hi < (interval j).lo
  endpoint_free : ∀ i r, r ∈ F →
    (r.left < (interval i).lo ∨ (interval i).hi < r.left) ∧
    (r.right < (interval i).lo ∨ (interval i).hi < r.right)
  inside_span : ∀ i, (∃ r ∈ F, r.left < (interval i).lo) ∧
    (∃ r ∈ F, (interval i).hi < r.right)
  strip : ∀ a b, g (stripFamily F a b) ≤
    (Finset.univ.filter (fun i => (interval i).InStrip a b)).card
  loss : ∀ (S : Finset Box), S ⊆ F → Slicable (fun r => r ∈ S) →
    ∀ H : Finset (Fin (g F)),
    (∀ i ∈ H, ∃ x, (interval i).Hit x ∧ ∀ r ∈ S, r.right ≤ x ∨ x ≤ r.left) →
    S.card + H.card ≤ g F

end
end AxisParallelGuillotineCuts.Guillotine
