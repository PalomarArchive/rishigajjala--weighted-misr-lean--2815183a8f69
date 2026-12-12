module

public import Audit.Encode
public import Median.Table

@[expose] public section

/-! Check the named table algorithm and its independent, fixed-epsilon
enumeration statement. The last lemma tests the strength of the interface. -/
noncomputable section
namespace Article
open Finset Convention
open scoped Classical
set_option autoImplicit false

def table (ε : ℝ) : Solver
  | .closed, F, w => MWISR.tableAlgorithm ε F.ids (raw F) (extend w)
  | .interior, F, w => MWISR.interiorTableAlgorithm ε F.ids (raw F) (extend w)

theorem theorem1 : Theorem1 table := by
  intro ε ep c F v w hw
  obtain ⟨P,p,e⟩ := attain_opt c F w
  rw [e]
  have m := (packed_iff v).mpr p
  apply And.intro
  · apply (packed_iff v).mp
    cases c with
    | closed => exact (MWISR.tableCertified ε ep F.ids (raw F) (extend w) (weights_nonneg hw)).1
    | interior =>
      rw [encode,MWISR.OpenInput.shrunk_packings (proper v)]
      exact (MWISR.interiorTableCertified ε ep F.ids (raw F) (extend w) (proper v)
        (weights_nonneg hw)).1
  · cases c with
    | closed => exact (MWISR.tableCertified ε ep F.ids (raw F) (extend w) (weights_nonneg hw)).2 P m
    | interior =>
      rw [encode,MWISR.OpenInput.shrunk_packings (proper v)] at m
      exact (MWISR.interiorTableCertified ε ep F.ids (raw F) (extend w) (proper v)
        (weights_nonneg hw)).2 P m

/-- The interior counterpart of the explicit counter in Median/Table.lean. -/
def interiorCounter : MWISR.Instrumented := fun ε s R w =>
  GridMW.LineCover.traced ε s (MWISR.OpenInput.shrunk s R) w

theorem interiorCount :
    MWISR.Enumeration MWISR.interiorTableAlgorithm interiorCounter := by
  constructor
  · intro ε s R w
    rw [MWISR.interior_table_eq]
    exact GridMW.LineCover.returns _ _ _ _
  · intro ε ep
    obtain ⟨k,h⟩ := GridMW.LineCover.polynomial ε ep
    exact ⟨k,fun s R w => h s (MWISR.OpenInput.shrunk s R) w⟩

/-- A check on the meaning of Enumeration alone. Its type would even
admit the following artificial counter. The public theorem instantiates a
different, concrete counting function. No cost claim uses this example. -/
theorem zeroCounter (A : MWISR.Algorithm) :
    MWISR.Enumeration A (fun ε s R w => (A ε s R w,0)) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ => ⟨0,fun _ _ _ => Nat.zero_le _⟩⟩

end Article
