module

public import Median.Trace
public import Median.Bits
public import OpenInput.Order
public import RectangleModel

@[expose] public section

open GridMW
noncomputable section
namespace MWISR
open OpenInput

theorem medianEnumerationCertified :
    Enumeration medianAlgorithm LineCover.traced :=
  ⟨LineCover.returns,LineCover.polynomial⟩

def medianInteriorAlgorithm : Algorithm :=
  fun ε s R w => medianAlgorithm ε s (shrunk s R) w

def medianRankedAlgorithm : Algorithm :=
  fun ε s R w => medianAlgorithm ε s (widened s R) w

theorem medianInteriorCertified : InteriorApproximation medianInteriorAlgorithm := by
  intro ε he s R w good hw
  have h := medianCertified ε he s (shrunk s R) w hw
  rw [shrunk_packings good] at h
  exact h

theorem medianRankedCertified : Approximation medianRankedAlgorithm := by
  intro ε he s R w hw
  have h := medianCertified ε he s (widened s R) w hw
  rw [widened_packings] at h
  exact h

theorem sameOrderMedian {s : Family} {R T : Rectangles} (h : SameOrder s R T)
    (ε : ℝ) (w : Values) :
    medianInteriorAlgorithm ε s R w = medianInteriorAlgorithm ε s T w ∧
    medianRankedAlgorithm ε s R w = medianRankedAlgorithm ε s T w := by
  simp [medianInteriorAlgorithm,medianRankedAlgorithm,h.shrunk_eq,h.widened_eq]

end MWISR
