module

public import Bands.Construction
public import Bands.Fees

@[expose] public section

/-!
# Small-box partition theorem

The resulting certificates use the actual box and original grid coordinates.
Every lighter label is accounted for by a reserved box, a direct charge,
or a certified horizontal support.
-/
noncomputable section
open Classical Finset CutCount
namespace Bands

theorem partition (B : Problem) (h : Valid B) : ∃ R : Result, Certified B R := by
  obtain ⟨R,loc,bounds,go⟩ := constructed h
  refine ⟨R,fun E he => (loc.term E he).2,loc.apart,loc.omitted,
    fun T ht => (loc.tests T ht).2,fun S hs => (loc.support S hs).2,
    ?_,bounds.size,bounds.tests,bounds.depth,direct_loss h loc bounds⟩
  intro i hi
  have m : i ∈ live B B.Q := mem_live.mpr ⟨hi,h.fit i (mem_union_right _ hi)⟩
  rcases go i m with kept | omitted | checked | marked
  · exact .inl kept
  · exact .inr (.inl (mem_filter.mpr ⟨hi,.inl omitted⟩))
  · exact .inr (.inl (mem_filter.mpr ⟨hi,.inr checked⟩))
  · exact .inr (.inr (mem_filter.mpr ⟨hi,marked⟩))

end Bands
