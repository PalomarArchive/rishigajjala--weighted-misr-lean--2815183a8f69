module

public import Guillotine.StrictRanks

@[expose] public section

/-!
# A packing on the integer grid and its inverse labeling

The inverse labeling recovers the original rectangle and the order of
every upper endpoint relative to every lower endpoint.
-/
noncomputable section
namespace Guillotine.StrictRank
open Finset GridDP
open scoped Classical
set_option autoImplicit false
variable {S : Finset Rect}

def family (S : Finset Rect) := univ.image (placed (S := S))

theorem mem_family {A : Rect} : A ∈ family S ↔ ∃ a : ↥S, placed a = A := by
  simp [family]

theorem size (S : Finset Rect) : (family S).card = S.card := by
  rw [family, card_image_of_injective _ place_inj, card_univ, Fintype.card_coe]

theorem grid (S : Finset Rect) : IntegerGrid (family S) := by
  unfold IntegerGrid
  rw [size, ← ranks, image_image]
  ext x
  constructor
  · intro hx
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    obtain ⟨a,rfl⟩ := mem_family.mp hA
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨(a,true,true),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(a,true,false),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(a,false,true),mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨(a,false,false),mem_univ _,rfl⟩
  · intro hx
    obtain ⟨⟨a,d,e⟩,_,rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨placed a, mem_family.mpr ⟨a,rfl⟩, ?_⟩
    change posAt a d e ∈ {posAt a true true, posAt a true false,
      posAt a false true, posAt a false false}
    cases d <;> cases e <;> simp

theorem closed (pack : Packing S) : ClosedPacking (family S) := by
  intro A hA B hB ne
  obtain ⟨a,rfl⟩ := mem_family.mp hA
  obtain ⟨b,rfl⟩ := mem_family.mp hB
  have distinct : a.val ≠ b.val := fun eq => ne (congrArg placed (Subtype.ext eq))
  rcases pack _ a.property _ b.property distinct with (h|h)|(h|h)
  · exact .inl (forward (a := a) (b := b) (d := true) h)
  · exact .inr (.inl (forward (a := b) (b := a) (d := true) h))
  · exact .inr (.inr (.inl (forward (a := a) (b := b) (d := false) h)))
  · exact .inr (.inr (.inr (forward (a := b) (b := a) (d := false) h)))

def back (S : Finset Rect) (A : Rect) : Rect :=
  if h : ∃ a : ↥S, placed a = A then h.choose.val else A

theorem back_placed (a : ↥S) : back S (placed a) = a.val := by
  have ex : ∃ b : ↥S, placed b = placed a := ⟨a,rfl⟩
  rw [back,dite_eq_left ex,place_inj ex.choose_spec]

theorem back_image (S : Finset Rect) : (family S).image (back S) = S := by
  ext A
  constructor
  · intro hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    obtain ⟨a,rfl⟩ := mem_family.mp hB
    rw [back_placed]
    exact a.property
  · intro hA
    let a : ↥S := ⟨A,hA⟩
    exact mem_image.mpr ⟨placed a,mem_family.mpr ⟨a,rfl⟩,back_placed a⟩

theorem back_order {A B : Rect} (hA : A ∈ family S) (hB : B ∈ family S) (d : Bool) :
    (proj d A).r ≤ (proj d B).l ↔ (proj d (back S A)).r ≤ (proj d (back S B)).l := by
  obtain ⟨a,rfl⟩ := mem_family.mp hA
  obtain ⟨b,rfl⟩ := mem_family.mp hB
  rw [back_placed,back_placed]
  exact ⟨backward,fun h => (forward (a := a) (b := b) (d := d) h).le⟩

end Guillotine.StrictRank
