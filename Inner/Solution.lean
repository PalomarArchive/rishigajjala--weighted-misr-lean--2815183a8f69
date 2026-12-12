module

public import Inner.Contact
public import Inner.Rounding

@[expose] public section

/-!
# Application of the local packing method to a small box

We return every legal expansion offered by the method. No chosen
comparison is used in constructing this menu.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Inner.Task

lemma Valid.offered {t : Task} (v : t.Valid) {f : LocalMethod} (hf : LocalTheorem f) :
    Offered t.A t.B t.j t.Q t.old (t.menu f) := by
  obtain ⟨safe,works⟩ := hf v.short v.layer v.h.scales.pos v.h.scales.small
  constructor
  · intro I m
    obtain ⟨Y,n,rfl⟩ := mem_image.mp m
    obtain ⟨s,p⟩ := safe Y n
    exact (v.expand_ok s p).1
  · refine ⟨t.Z,v.z,?_⟩
    intro F sub apart inside _ live C parts cert
    have c := of_reserved (t := t) sub apart inside live parts cert
    obtain ⟨Y,m,a⟩ := works _ c.sub c.packed (c.independent v)
    obtain ⟨s,p⟩ := safe Y m
    exact ⟨t.expand Y,mem_image_of_mem _ m,
      (c.pass v s a).trans_eq (v.expand_ok s p).2.symm⟩

end Inner.Task

def innerMenu (f : LocalMethod) : Menu := fun A B j Q old =>
  let t : Inner.Task := ⟨A,B,j,Q,old,coarseGrid A B j Q⟩
  t.menu f

theorem menu_correct (f : LocalMethod) (hf : LocalTheorem f) : MenuCorrect (innerMenu f) := by
  intro A B j Q old h b pj _ g outer sm stored
  let t : Inner.Task := ⟨A,B,j,Q,old,coarseGrid A B j Q⟩
  have valid : t.Valid := ⟨h,b,pj,outer,sm,stored,coarseValid h b g sm⟩
  exact valid.offered hf

end GridMW
