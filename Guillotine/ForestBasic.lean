module

public import Guillotine.Interface

@[expose] public section

/-! Turning a slicing tree and taking a subfamily of a row forest. -/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false

theorem Sep.turn {S : Finset Rect} (h : Sep S) : Sep (S.image Rect.turn) := by
  induction h with
  | leaf sm => exact Sep.leaf (card_image_le.trans sm)
  | vertical t c _ _ l r =>
    rw [image_union]
    refine Sep.horizontal t ⟨?_,?_⟩ l r
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact c.1 b hb
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact c.2 b hb
  | horizontal t c _ _ l r =>
    rw [image_union]
    refine Sep.vertical t ⟨?_,?_⟩ l r
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact c.1 b hb
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact c.2 b hb

theorem Rows.sub {k : ℕ} {S T : Finset Rect} (h : Rows k S) (s : T ⊆ S) : Rows k T := by
  induction h generalizing T with
  | @node A C F loc sm w _ ih =>
    have e : T = (A ∩ T) ∪ C.biUnion (fun q => F q ∩ T) := by
      ext a
      constructor
      · intro ha
        rcases mem_union.mp (s ha) with z|z
        · exact mem_union_left _ (mem_inter.mpr ⟨z,ha⟩)
        obtain ⟨q,hq,m⟩ := mem_biUnion.mp z
        exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨m,ha⟩⟩)
      · intro ha
        rcases mem_union.mp ha with z|z
        · exact (mem_inter.mp z).2
        obtain ⟨_,_,m⟩ := mem_biUnion.mp z
        exact (mem_inter.mp m).2
    rw [e]
    exact Rows.node (loc.sub inter_subset_left) ((card_le_card inter_subset_left).trans sm)
      (fun q hq a ha => w q hq a (mem_inter.mp ha).1)
      (fun q hq => ih q hq inter_subset_left)

end Guillotine
