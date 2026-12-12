module

public import Rounding.Finite
public import LPGrid.Solution

@[expose] public section

open Classical Finset
noncomputable section
namespace MWISR

/-- The LP algorithm first takes any optimal fractional solution.
It then computes the labels, marks, portions, best tick, and integral
output. Each maximum after the LP is over a finite, explicit list. -/
def lpAlgorithm : LPAlgorithm := PackingLP.solve LPGrid.cert

theorem lpCertified : LPApproximation lpAlgorithm :=
  PackingLP.solve_ok LPGrid.cert

/-- Feasibility and the same guarantee for each tie in the choice
of optimal LP solution. -/
theorem anyOptimum {s : Family} {R : Rectangles} {w x : Values}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : PackingLP.Optimal s R w x) :
    let I := PackingLP.takeOptimum LPGrid.cert hx
    I ∈ packings s R ∧ gain s w x ≤ 262144 * ∑ i ∈ I, w i :=
  PackingLP.optimal_result LPGrid.cert hw hx

end MWISR
