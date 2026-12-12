module

public import OpenInput.Equivalence
public import Glue.EndToEnd
public import Rounding.Solution

@[expose] public section

/-!
# Approximation via small integer coordinates

Both algorithms are applied only after comparing the endpoints of the
original rectangles and replacing them by integers in `[0, 8n+2]`. Labels
and weights are unchanged. The interior versions require positive area.
The closed versions allow boundary contacts, points and segments.
-/
open Classical Finset
noncomputable section
namespace MWISR
open OpenInput
set_option autoImplicit false

def interiorAlgorithm : Algorithm := fun ε s R w => algorithm ε s (shrunk s R) w

def interiorLPAlgorithm : LPAlgorithm := fun s R w => lpAlgorithm s (shrunk s R) w

def rankedAlgorithm : Algorithm := fun ε s R w => algorithm ε s (widened s R) w

def rankedLPAlgorithm : LPAlgorithm := fun s R w => lpAlgorithm s (widened s R) w

theorem interiorCertified : InteriorApproximation interiorAlgorithm := by
  intro ε p s R w hR hw
  have h := certified ε p s (shrunk s R) w hw
  rw [shrunk_packings hR] at h
  exact h

theorem interiorLPCertified : InteriorLPApproximation interiorLPAlgorithm := by
  intro s R w hR hw
  obtain ⟨h,q⟩ := lpCertified s (shrunk s R) w hw
  rw [shrunk_packings hR] at h
  exact ⟨h,fun x hx => q x ((shrunk_feas hR x).mpr hx)⟩

theorem rankedCertified : Approximation rankedAlgorithm := by
  intro ε p s R w hw
  have h := certified ε p s (widened s R) w hw
  rw [widened_packings] at h
  exact h

theorem rankedLPCertified : LPApproximation rankedLPAlgorithm := by
  intro s R w hw
  obtain ⟨h,q⟩ := lpCertified s (widened s R) w hw
  rw [widened_packings] at h
  exact ⟨h,fun x hx => q x ((widened_feas s R x).mpr hx)⟩

end MWISR
