module

public import Guillotine.Tags
public import Guillotine.LinePlans

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

namespace Paint
variable {k d c : ℕ} {A B C D S : Finset Rect} {q a : Rect}
  {σ J : Type} {ok : σ → Prop} {allow : σ → Fin c → Rect → Prop}
  {s t : σ} {f : J → Fin c} {U : J → Finset Rect} {X Y : J → Cuts}

/-! At most one surviving rectangle per row. Remember both cut directions
by color and protect a median coordinate of the longer list. -/
namespace Last

abbrev Memory := Tags 25 × Tags 25
def Good (s : Memory) := s.1.card + s.2.card ≤ 24
def may (s : Memory) (i : Fin 25) (a : Rect) :=
  Free s.1 i a.x ∧ Free s.2 i a.y

variable {z : Memory}

lemma choices (g : Good z) : ∃ i, ∀ a, may z i a := by
  let b := z.1.image Prod.snd ∪ z.2.image Prod.snd
  have u : b.card ≤ z.1.card + z.2.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  obtain ⟨f,_,h⟩ := fresh (bad := b) (n := 1) (Nat.add_le_add_right (u.trans g) 1)
  exact ⟨f 0,fun a => ⟨free_of_new (fun m => h 0 (mem_union_left _ m)) a.x,
    free_of_new (fun m => h 0 (mem_union_right _ m)) a.y⟩⟩

lemma select (g : Good z) :
    ∃ (axis : Bool) (t : ℝ), ∀ q : Rect, ¬(if axis then q.x else q.y).Hit t →
       (trace z.1 q.x).card + (trace z.2 q.y).card ≤ 18 := by
  unfold Good at g
  rcases le_total z.1.card z.2.card with h|h
  · obtain ⟨t,p⟩ := median_tag z.2
    refine ⟨false,t,?_⟩
    intro q miss
    have a := p q.y miss
    have b := trace_size z.1 q.x
    omega
  · obtain ⟨t,p⟩ := median_tag z.1
    refine ⟨true,t,?_⟩
    intro q miss
    have a := p q.x miss
    have b := trace_size z.2 q.y
    omega

theorem step (v : Local A C) (one : A.card ≤ 1) (z : Memory) (g : Good z) :
    Step 0 Good may z A C := by
  obtain ⟨i,free⟩ := choices g
  obtain ⟨axis,t,half⟩ := select g
  obtain ⟨X,Y,p,u⟩ := singlePlans v one axis t
  apply assign_one v (empty_subset _) (le_refl 0) Subset.rfl p
    (fun a _ => free a) (fun _ m => .inr m)
  intro q m
  let b := (trace z.1 q.x ∪ tint i (X q), trace z.2 q.y ∪ tint i (Y q))
  refine ⟨b,?_,?_,?_⟩
  · have l := (card_union_le (trace z.1 q.x) _).trans
      (Nat.add_le_add_left (tint_size i (X q)) _)
    have r := (card_union_le (trace z.2 q.y) _).trans
      (Nat.add_le_add_left (tint_size i (Y q)) _)
    apply (Nat.add_le_add l r).trans
    obtain ⟨cnt,clean⟩ := u q m
    by_cases hit : (if axis then q.x else q.y).Hit t
    · obtain ⟨l0,r0⟩ := clean hit
      simp only [l0,r0,card_empty,add_zero]
      exact (Nat.add_le_add (trace_size _ _) (trace_size _ _)).trans g
    · have e := half q hit
      omega
  · intro j a sub h
    exact ⟨Free.up h.1 sub.1,Free.up h.2 sub.2⟩
  · intro a _ h
    exact ⟨Free.avoid h.1 subset_union_right,Free.avoid h.2 subset_union_right⟩

theorem zero {Z : Finset Rect} (h : Rows 0 Z) : Z = ∅ := by
  induction h with
  | @node A C F v sm w sub ih =>
    have u := card_eq_zero.mp (Nat.eq_zero_of_le_zero sm)
    rw [u,empty_union]
    exact eq_empty_iff_forall_notMem.mpr fun a m => by
      obtain ⟨q,hq,y⟩ := mem_biUnion.mp m
      exact notMem_empty _ (ih q hq ▸ y : a ∈ (∅ : Finset Rect))

theorem painted (r : Rows 1 S) : Colorable 25 S := by
  have ok0 : Good (∅,∅) := by simp [Good]
  obtain ⟨D,_,h,U,v,k⟩ := traverse step r ok0
  refine ⟨U,fun i => ⟨(v i).1,(v i).2.1⟩,?_⟩
  intro a m
  exact (k a m).resolve_left (by rw [zero h]; simp)

end Last

end Paint

end Guillotine
