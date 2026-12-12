module

public import Guillotine.StrictGrid

@[expose] public section

/-!
# Transporting guillotine trees through the perturbation

A nonempty first child can cut at its greatest upper endpoint. Thus only
comparisons between upper and lower endpoints determine separability.
-/
noncomputable section
namespace Guillotine.StrictRank
open Finset GridDP
open scoped Classical
set_option autoImplicit false

variable {S U V : Finset Rect} {f : Rect → Rect} {k : ℕ}

def Preserves (S : Finset Rect) (f : Rect → Rect) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ d : Bool, (proj d A).r ≤ (proj d B).l →
    (proj d (f A)).r ≤ (proj d (f B)).l

private theorem join {d : Bool} {z : ℝ} (ok : Preserves S f)
    (sub : U ∪ V ⊆ S) (cut : SplitAt (proj d) z U V)
    (l : Sep (U.image f)) (r : Sep (V.image f)) : Sep ((U ∪ V).image f) := by
  rcases U.eq_empty_or_nonempty with e|ne
  · simpa only [e,empty_union] using r
  obtain ⟨a,ha,mx⟩ := U.exists_max_image (fun x => (proj d (f x)).r) ne
  have split : SplitAt (proj d) (proj d (f a)).r (U.image f) (V.image f) := by
    constructor
    · intro A hA
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hA
      exact mx b hb
    · intro B hB
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
      exact ok _ (sub (mem_union_left _ ha)) _ (sub (mem_union_right _ hb)) d
        ((cut.1 a ha).trans (cut.2 b hb))
  rw [image_union]
  cases d
  · exact .horizontal _ split l r
  · exact .vertical _ split l r

theorem Preserves.sep (ok : Preserves S f) (sub : U ⊆ S) (tree : Sep U) :
    Sep (U.image f) := by
  induction tree with
  | leaf small => exact .leaf (card_image_le.trans small)
  | vertical _ cut _ _ l r =>
    exact join (d := true) ok sub cut (l (subset_union_left.trans sub))
      (r (subset_union_right.trans sub))
  | horizontal _ cut _ _ l r =>
    exact join (d := false) ok sub cut (l (subset_union_left.trans sub))
      (r (subset_union_right.trans sub))

theorem Preserves.colors (ok : Preserves S f) (h : Colorable k S) :
    Colorable k (S.image f) := by
  obtain ⟨parts,valid,cover⟩ := h
  refine ⟨fun i => (parts i).image f,
    fun i => ⟨image_mono _ (valid i).1,ok.sep (valid i).1 (valid i).2⟩,?_⟩
  intro A hA
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  obtain ⟨i,hi⟩ := cover B hB
  exact ⟨i,mem_image_of_mem _ hi⟩

theorem back_preserves (S : Finset Rect) : Preserves (family S) (back S) :=
  fun _ hA _ hB d => (back_order hA hB d).mp

theorem back_card (sub : U ⊆ family S) : (U.image (back S)).card = U.card := by
  have inj : Set.InjOn (back S) (family S) :=
    card_image_iff.mp (by rw [back_image,size])
  exact card_image_iff.mpr (inj.mono sub)

theorem back_sub (sub : U ⊆ family S) : U.image (back S) ⊆ S :=
  (image_mono _ sub).trans (back_image S).subset

/-- The forward labeling, defined arbitrarily off the input. -/
def place (S : Finset Rect) (A : Rect) : Rect :=
  if h : A ∈ S then placed (S := S) ⟨A,h⟩ else A

theorem place_preserves (S : Finset Rect) : Preserves S (place S) := by
  intro A hA B hB d h
  rw [place,dite_eq_left hA,place,dite_eq_left hB]
  exact (forward (a := ⟨A,hA⟩) (b := ⟨B,hB⟩) (d := d) h).le

theorem recover (sub : U ⊆ family S) : (U.image (back S)).image (place S) = U := by
  rw [image_image]
  refine (image_congr (g := id) ?_).trans (by simp)
  intro A hA
  obtain ⟨a,rfl⟩ := mem_family.mp (sub hA)
  simp only [Function.comp_apply,back_placed,place,dite_eq_left a.property,id_eq]

/-- Exact transport of trees in both directions on every subset. -/
theorem sep_iff (sub : U ⊆ family S) : Sep U ↔ Sep (U.image (back S)) := by
  refine ⟨(back_preserves S).sep sub,?_⟩
  intro h
  exact recover sub ▸ (place_preserves S).sep (back_sub sub) h

theorem colors_iff (S : Finset Rect) (k : ℕ) :
    Colorable k (family S) ↔ Colorable k S := by
  constructor
  · intro h
    exact back_image S ▸ (back_preserves S).colors h
  · intro h
    have e := recover (Subset.refl (family S))
    rw [back_image] at e
    exact e ▸ (place_preserves S).colors h

end Guillotine.StrictRank
