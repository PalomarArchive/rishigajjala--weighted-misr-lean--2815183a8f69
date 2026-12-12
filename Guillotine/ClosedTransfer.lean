module

public import Guillotine.ClosedRank

@[expose] public section

/-!
# Transporting slicing trees in both directions

A strict original cut at p can be moved to marker(p) minus two, even
when p is not an input endpoint. Conversely, in a ranked slicing tree
restrict the two sides of each split to their original labels. Distinct
selected labels must have distinct ranked images for the leaf case.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
open MWISR

variable {s U V T : Family} {R : Rectangles} {w : Values} {i j : ℕ} {d : Bool} {p : ℝ}
variable {A B : Finset Rect} {a b : Rect}
namespace ClosedGrid
open GridMW (endpoints Xends Yends marker mark_sep mark_mono)
open OpenInput (widen widened end_mem)
open GridDP (proj)

theorem push_cut (h : ClosedCut R d p U V) (m : U ⊆ s) :
    SplitAt (proj d) (marker (endpoints s (closedAxis R d)) p - 2)
      (U.image (embed s R)) (V.image (embed s R)) := by
  let X := endpoints s (closedAxis R d)
  constructor
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [proj_embed]
    change marker X (closedAxis R d i).hi + 1 ≤ marker X p - 2
    have e : (closedAxis R d i).hi ∈ X := end_mem _ (m hi)
    linarith [mark_sep e (h.1 i hi)]
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    rw [proj_embed]
    change marker X p - 2 ≤ marker X (closedAxis R d j).lo - 1
    linarith [mark_mono X (h.2 j hj).le]

theorem push_sep (h : ClosedSep R T) (m : T ⊆ s) : Sep (T.image (embed s R)) := by
  induction h with
  | leaf sm => exact Sep.leaf (card_image_le.trans sm)
  | @split U V d p h _ _ l r =>
    have left : U ⊆ s := subset_union_left.trans m
    have cut := push_cut h left
    have a := l left
    have b := r (subset_union_right.trans m)
    rw [image_union]
    cases d
    · exact Sep.horizontal _ cut a b
    · exact Sep.vertical _ cut a b

def Pulls (s : Family) (R : Rectangles) (A : Finset Rect) : Prop :=
  ∀ T ⊆ s, Set.InjOn (embed s R) ↑T → T.image (embed s R) ⊆ A → ClosedSep R T

private theorem pull_split (d : Bool) (l : Pulls s R A) (r : Pulls s R B)
    (cut : SplitAt (proj d) p A B) : Pulls s R (A ∪ B) := by
  intro T m inj h
  let U := T.filter fun i => embed s R i ∈ A
  let V := T.filter fun i => embed s R i ∈ B
  have u : U ⊆ T := filter_subset _ _
  have v : V ⊆ T := filter_subset _ _
  have e : T = U ∪ V := by
    apply Subset.antisymm _ (union_subset u v)
    intro i hi
    rcases mem_union.mp (h (mem_image_of_mem _ hi)) with ha|hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hb⟩)
  have left : U.image (embed s R) ⊆ A := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  have right : V.image (embed s R) ⊆ B := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  have hl := l U (u.trans m) (inj.mono (fun _ x => u x)) left
  have hr := r V (v.trans m) (inj.mono (fun _ x => v x)) right
  rw [e]
  apply ClosedSep.join d hl hr
  intro i hi j hj
  exact (split_iff R d (m (u hi)) j).mp
    ((cut.1 _ (mem_filter.mp hi).2).trans (cut.2 _ (mem_filter.mp hj).2))

private theorem pull_tree (s : Family) (R : Rectangles) (h : Sep A) : Pulls s R A := by
  induction h with
  | leaf sm =>
    intro T _ inj m
    apply ClosedSep.leaf
    rw [← card_image_of_injOn inj]
    exact (card_le_card m).trans sm
  | vertical _ cut _ _ l r => exact pull_split true l r cut
  | horizontal _ cut _ _ l r => exact pull_split false l r cut

theorem pull_sep (m : T ⊆ s) (inj : Set.InjOn (embed s R) ↑T)
    (h : Sep (T.image (embed s R))) : ClosedSep R T :=
  pull_tree s R h T m inj Subset.rfl

/-- An exact description of strict separability, including ties. -/
theorem sep_iff (R : Rectangles) (m : T ⊆ s) :
    ClosedSep R T ↔ Set.InjOn (embed s R) ↑T ∧ Sep (T.image (embed s R)) :=
  ⟨fun h => ⟨injective (h.packed m),push_sep h m⟩,fun h => pull_sep m h.1 h.2⟩

end ClosedGrid
end Guillotine
