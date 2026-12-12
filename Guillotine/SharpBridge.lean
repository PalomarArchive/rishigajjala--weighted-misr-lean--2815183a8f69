module

public import GuillotineStatement
public import AxisParallelGuillotineCuts.Analysis.Geometry.Guillotine

@[expose] public section

/-!
# Transport of the lower-bound construction

The construction separates even the *closed* rectangles, so it gives a
packing in the present sense. Both cutting trees allow weak inequalities.
The construction uses predicates at nodes and this formulation uses finsets.
-/
noncomputable section
namespace Guillotine.SharpBridge
open Finset
open AxisParallelGuillotineCuts.Guillotine (Box Slicable slicable_restrict g le_g)

/-- Group each pair of endpoints into an interval, without changing coordinates. -/
def view : Box ≃ Rect where
  toFun q := ⟨⟨q.left, q.right, q.width_pos⟩, ⟨q.bot, q.top, q.height_pos⟩⟩
  invFun A := ⟨A.x.l, A.x.r, A.y.l, A.y.r, A.x.pos, A.y.pos⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem packed {F : Finset Box} (p : AxisParallelGuillotineCuts.Guillotine.Packing F) :
    Packing (F.image view) := by
  intro A hA B hB ne
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
  rcases p a ha b hb (fun e => ne (congrArg view e)) with h|h|h|h
  · exact .inl (.inl h.le)
  · exact .inl (.inr h.le)
  · exact .inr (.inl h.le)
  · exact .inr (.inr h.le)

theorem slice {T : Finset Rect} (h : Sep T) : Slicable (fun q => view q ∈ T) := by
  induction h with
  | leaf small =>
    exact .leaf _ fun a b ha hb => view.injective (card_le_one_iff.mp small ha hb)
  | vertical t cut _ _ il ir =>
    simp only [mem_union]
    exact .vert t (fun q hq => cut.1 (view q) hq) (fun q hq => cut.2 (view q) hq) il ir
  | horizontal t cut _ _ il ir =>
    simp only [mem_union]
    exact .horiz t (fun q hq => cut.1 (view q) hq) (fun q hq => cut.2 (view q) hq) il ir

theorem size_le {F : Finset Box} {T : Finset Rect} (sub : T ⊆ F.image view)
    (h : Sep T) : T.card ≤ g F := by
  let U := F.filter fun q => view q ∈ T
  have cover : T ⊆ U.image view := by
    intro A hA
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (sub hA)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hq,hA⟩)
  have ok : Slicable (fun q => q ∈ U) :=
    slicable_restrict (slice h) fun _ hq => (mem_filter.mp hq).2
  exact ((card_le_card cover).trans card_image_le).trans (le_g (filter_subset _ _) ok)

end Guillotine.SharpBridge
