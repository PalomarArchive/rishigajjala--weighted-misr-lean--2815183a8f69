module

public import AxisParallelGuillotineCuts.Analysis.Geometry.CuttingTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section
open Classical

abbrev Box := Rect ℝ
noncomputable instance : DecidableEq Box := Classical.decEq _

/-- Closed rectangles in the input are disjoint even along their boundaries. -/
def DisjointBoxes (a b : Box) : Prop :=
  a.right < b.left ∨ b.right < a.left ∨ a.top < b.bot ∨ b.top < a.bot

def Packing (F : Finset Box) : Prop := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → DisjointBoxes a b

theorem slicable_restrict {S T : Family ℝ} (h : Slicable S) (sub : ∀ a, T a → S a) :
    Slicable T := by
  induction h generalizing T with
  | leaf S one =>
    exact .leaf T (fun a b ha hb => one a b (sub a ha) (sub b hb))
  | @vert L R x lo hi _ _ il ir =>
    let U : Family ℝ := fun q => T q ∧ L q
    let V : Family ℝ := fun q => T q ∧ R q
    have eq : T = (fun q => U q ∨ V q) := by
      funext q
      apply propext
      constructor
      · intro hq
        exact (sub q hq).elim (fun hl => Or.inl ⟨hq,hl⟩) (fun hr => Or.inr ⟨hq,hr⟩)
      · intro hq
        exact hq.elim And.left And.left
    exact eq ▸ Slicable.vert (L := U) (R := V) x (fun q hq => lo q hq.2)
      (fun q hq => hi q hq.2) (il (fun _ hq => hq.2)) (ir (fun _ hq => hq.2))
  | @horiz L R y lo hi _ _ il ir =>
    let U : Family ℝ := fun q => T q ∧ L q
    let V : Family ℝ := fun q => T q ∧ R q
    have eq : T = (fun q => U q ∨ V q) := by
      funext q
      apply propext
      constructor
      · intro hq
        exact (sub q hq).elim (fun hl => Or.inl ⟨hq,hl⟩) (fun hr => Or.inr ⟨hq,hr⟩)
      · intro hq
        exact hq.elim And.left And.left
    exact eq ▸ Slicable.horiz (L := U) (R := V) y (fun q hq => lo q hq.2)
      (fun q hq => hi q hq.2) (il (fun _ hq => hq.2)) (ir (fun _ hq => hq.2))

def saved (F : Finset Box) : Finset (Finset Box) := F.powerset.filter (fun A => Slicable (fun r => r ∈ A))

theorem mem_saved {F A : Finset Box} : A ∈ saved F ↔ A ⊆ F ∧ Slicable (fun r => r ∈ A) := by
  simp [saved]

theorem saved_nonempty (F : Finset Box) : (saved F).Nonempty := by
  refine ⟨∅,mem_saved.mpr ⟨Finset.empty_subset F, .leaf _ ?_⟩⟩
  simp

/-- The largest number separable out of the given finite family, as defined in the manuscript. -/
def g (F : Finset Box) : ℕ := (saved F).sup Finset.card

theorem exists_optimum (F : Finset Box) :
    ∃ A ⊆ F, Slicable (fun r => r ∈ A) ∧ A.card = g F := by
  obtain ⟨A,hA,eq⟩ := Finset.exists_mem_eq_sup (s := saved F) (saved_nonempty F) Finset.card
  exact ⟨A,(mem_saved.mp hA).1,(mem_saved.mp hA).2,eq.symm⟩

theorem le_g {A F : Finset Box} (sub : A ⊆ F) (ok : Slicable (fun r => r ∈ A)) : A.card ≤ g F :=
  Finset.le_sup (f := Finset.card) (mem_saved.mpr ⟨sub,ok⟩)

theorem g_mono {S T : Finset Box} (h : S ⊆ T) : g S ≤ g T := by
  obtain ⟨A,hA,ok,eq⟩ := exists_optimum S
  rw [←eq]
  exact le_g (hA.trans h) ok

theorem g_le_card (F : Finset Box) : g F ≤ F.card := by
  obtain ⟨A,hA,_,eq⟩ := exists_optimum F
  rw [←eq]
  exact Finset.card_le_card hA

@[simp] theorem g_empty : g ∅ = 0 := by simpa using g_le_card ∅

theorem g_join_vert {A B : Finset Box} (x : ℝ)
    (lo : ∀ r ∈ A, r.right ≤ x) (hi : ∀ r ∈ B, x ≤ r.left) : g A + g B ≤ g (A ∪ B) := by
  obtain ⟨U,ua,su,cu⟩ := exists_optimum A
  obtain ⟨V,vb,sv,cv⟩ := exists_optimum B
  have dis : Disjoint U V := Finset.disjoint_left.mpr (fun r hU hV =>
    (not_le_of_gt r.width_pos) ((lo r (ua hU)).trans (hi r (vb hV))))
  rw [←cu, ←cv, ←Finset.card_union_of_disjoint dis]
  apply le_g (Finset.union_subset_union ua vb)
  have h := Slicable.vert x (fun r (hr : r ∈ U) => lo r (ua hr))
    (fun r (hr : r ∈ V) => hi r (vb hr)) su sv
  simpa only [Finset.mem_union] using h

end
end AxisParallelGuillotineCuts.Guillotine
