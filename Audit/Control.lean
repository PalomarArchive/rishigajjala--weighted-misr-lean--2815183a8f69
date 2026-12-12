module

public import Audit.TwoPlus

@[expose] public section

/-! A negative control for interpreting the types.
An exhaustive maximizer satisfies the quality requirement. Counting zero
objects for that maximizer also satisfies the bare enumeration interface.
This counter is *not* the one used by the published solver. -/
noncomputable section
namespace Article.Control
open Finset
open scoped Classical
set_option autoImplicit false

lemma existsBest (s : MWISR.Family) (R : MWISR.Rectangles) (w : MWISR.Values) :
    ∃ U ∈ MWISR.packings s R, ∀ V ∈ MWISR.packings s R, (∑ i ∈ V, w i) ≤ ∑ i ∈ U, w i :=
  exists_max_image (MWISR.packings s R) (fun V => ∑ i ∈ V, w i)
    ⟨∅,by simp [MWISR.packings]⟩

def exhaustive : MWISR.Algorithm := fun _ s R w => (existsBest s R w).choose

theorem counterTest :
    MWISR.Approximation exhaustive ∧
    MWISR.Enumeration exhaustive (fun ε s R w => (exhaustive ε s R w,0)) := by
  refine ⟨?_,zeroCounter exhaustive⟩
  intro ε h s R w hw
  have p := (existsBest s R w).choose_spec
  refine ⟨p.1,?_⟩
  intro V m
  have sub := mem_powerset.mp (mem_filter.mp m).1
  have nn : 0 ≤ ∑ i ∈ V, w i := sum_nonneg fun _ k => hw _ (sub k)
  exact (div_le_self nn (by linarith : 1 ≤ 2+ε)).trans (p.2 V m)

end Article.Control
