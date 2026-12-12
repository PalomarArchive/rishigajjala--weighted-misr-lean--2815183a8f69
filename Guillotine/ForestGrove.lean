module

public import Guillotine.ForestBounds

@[expose] public section

/-!
# A forest as a separable set of roots

The current roots must avoid the old records of their own color. A
subproblem is free to make its root boxes smaller. The upper bound on
their extent is enough to join two forests across any clean split.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace ForestProof
variable {k : ℕ} {d : Bool} {U V S T A B C D : Family} {a b q : Rect}
variable {w v z : Wall} {p t : ℝ}

/-- Each root encloses a tree of the chosen orientation, and the
trees together cover the proposed color class S. -/
def Grove (k : ℕ) (d : Bool) (U D S : Family) : Prop :=
  ∃ (C : Family) (F : Rect → Family), Sep C ∧ Stored C F ∧
    (∀ q ∈ C, Tight U q) ∧ (∀ q ∈ C, ∀ a ∈ D, a.Apart q) ∧
    (∀ q ∈ C, Rows k ((F q).image (view d))) ∧ S ⊆ C.biUnion F

theorem Grove.empty (k : ℕ) (d : Bool) (U D : Family) : Grove k d U D ∅ :=
  ⟨∅,fun _ => ∅,Sep.empty,by simp [Stored],by simp,by simp,by simp,empty_subset _⟩

theorem Grove.relax (h : Grove k d U D S) (s : U ⊆ V)
    (r : ∀ q, Tight U q → (∀ a ∈ D, a.Apart q) → ∀ a ∈ B, a.Apart q) :
    Grove k d V B S := by
  obtain ⟨C,F,c,u,t,m,f,e⟩ := h
  exact ⟨C,F,c,u,fun q hq => (t q hq).mono s,
    fun q hq => r q (t q hq) (m q hq),f,e⟩

theorem Grove.join (cut : SplitAt (edge w) p U V)
    (hl : Grove k d U D S) (hr : Grove k d V D T) :
    Grove k d (U ∪ V) D (S ∪ T) := by
  obtain ⟨L,f,sl,wl,tl,ml,rl,cl⟩ := hl
  obtain ⟨R,g,sr,wr,tr,mr,rr,cr⟩ := hr
  let F := fun q => if q ∈ L then f q else g q
  have e := split_tight cut tl tr
  have fl : ∀ q ∈ L, F q = f q := fun _ h => ite_eq_left h
  have fr : ∀ q ∈ R, F q = g q := fun _ h => ite_eq_right (split_disjoint e h)
  refine ⟨L ∪ R,F,cut_sep _ _ e sl sr,?_,?_,?_,?_,?_⟩
  · intro q hq
    rcases mem_union.mp hq with h|h
    · rw [fl _ h]
      exact wl q h
    · rw [fr _ h]
      exact wr q h
  · intro q hq
    rcases mem_union.mp hq with h|h
    · exact (tl q h).mono subset_union_left
    · exact (tr q h).mono subset_union_right
  · intro q hq
    exact (mem_union.mp hq).elim (ml q) (mr q)
  · intro q hq
    rcases mem_union.mp hq with h|h
    · rw [fl _ h]
      exact rl _ h
    · rw [fr _ h]
      exact rr _ h
  · intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨q,hq,m⟩ := mem_biUnion.mp (cl h)
      exact mem_biUnion.mpr ⟨q,mem_union_left _ hq,(fl _ hq).symm ▸ m⟩
    · obtain ⟨q,hq,m⟩ := mem_biUnion.mp (cr h)
      exact mem_biUnion.mpr ⟨q,mem_union_right _ hq,(fr _ hq).symm ▸ m⟩

/-- Adjoin a new top row made of some of the records avoided by the roots. -/
theorem Grove.adjoin (h : Grove k d U D S) (m : A ⊆ D) (hA : Packing A)
    (sm : A.card ≤ k) (line : ∃ t, ∀ a ∈ A, (view d a).y.Hit t) :
    Rows k ((A ∪ S).image (view d)) := by
  obtain ⟨C,F,c,u,_,miss,r,e⟩ := h
  let G := fun q => (F (view d q)).image (view d)
  have v : Local (A.image (view d)) (C.image (view d)) := by
    obtain ⟨t,ht⟩ := line
    refine ⟨⟨t,?_⟩,view_pack d hA,view_sep d c,?_⟩
    · intro a ha
      obtain ⟨a,hA0,rfl⟩ := mem_image.mp ha
      exact ht a hA0
    · intro a ha q hq
      obtain ⟨a,hA0,rfl⟩ := mem_image.mp ha
      obtain ⟨q,hQ0,rfl⟩ := mem_image.mp hq
      exact view_apart d (miss q hQ0 a (m hA0))
  have st : Stored (C.image (view d)) G := by
    intro q hq a ha
    obtain ⟨q,hQ0,rfl⟩ := mem_image.mp hq
    simp only [G,view_view] at ha
    obtain ⟨a,hA0,rfl⟩ := mem_image.mp ha
    exact view_within d (u q hQ0 a hA0)
  have kids : ∀ q ∈ C.image (view d), Rows k (G q) := by
    intro q hq
    obtain ⟨q,hQ0,rfl⟩ := mem_image.mp hq
    simp only [G,view_view]
    exact r q hQ0
  apply (Rows.node v (card_image_le.trans sm) st kids).sub
  rw [image_union]
  apply union_subset_union (Subset.refl _)
  intro a ha
  obtain ⟨a,hA0,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,m⟩ := mem_biUnion.mp (e hA0)
  refine mem_biUnion.mpr ⟨view d q,mem_image_of_mem _ hq,?_⟩
  simp only [G,view_view]
  exact mem_image_of_mem _ m

theorem Grove.finish (h : Grove k d U D S) : Rows k (S.image (view d)) := by
  have e : Packing ∅ := by simp [Packing]
  simpa only [empty_union] using h.adjoin (empty_subset _) e (by simp) ⟨0,by simp⟩

/-- A new row and all its descendants become a single root in the
enclosing box. This slot has no older records left to avoid. -/
theorem Grove.tree (u : S ⊆ U) (r : Rows k (S.image (view d))) : Grove k d U ∅ S := by
  rcases U.eq_empty_or_nonempty with e|e
  · rw [e] at u ⊢
    rw [subset_empty.mp u]
    exact empty k d _ _
  obtain ⟨q,t,h⟩ := enclose e
  refine ⟨{q},fun _ => S,Sep.single _,?_,?_,by simp,fun _ _ => r,?_⟩
  · intro z hz a ha
    rw [mem_singleton.mp hz]
    exact h a (u ha)
  · intro z hz
    exact (mem_singleton.mp hz).symm ▸ t
  · intro a ha
    exact mem_biUnion.mpr ⟨q,mem_singleton_self _,ha⟩

end ForestProof
end Guillotine
