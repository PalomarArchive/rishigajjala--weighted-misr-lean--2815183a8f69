module

public import Layer.Plan

@[expose] public section

/-! The answers chosen independently in the child states are mutually
compatible. One designated child may be kept outside all records. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

variable {P : Plan A s I} {z z' : Hole}

structure Fill (P : Plan A s I) (prev : Cache) where
  chosen : Hole → IDs
  legal : ∀ z ∈ P.slots, A.admissible (P.state z) (chosen z)
  live : ∀ z ∈ P.slots, chosen z ∈ prev (P.state z)

namespace Fill
variable (W : Fill P prev)

def all := layer A.plane I ∪ P.slots.biUnion W.chosen

theorem in_all (hz : z ∈ P.slots) (hx : x ∈ W.chosen z) : x ∈ W.all :=
  mem_union_right _ (mem_biUnion.mpr ⟨z,hz,hx⟩)

theorem layer_in (P : Plan A s I) (W : Fill P prev) :
    layer A.plane I ⊆ W.all := subset_union_left

theorem cell (hz : z ∈ P.slots) (hx : x ∈ W.chosen z) : Inside A.plane x z.2 := by
  have h := (allows_of_sub (W.legal z hz).1 _ hx).2.1
  rw [(P.info hz).2.2.1] at h
  exact h

theorem ok (hz : z ∈ P.slots) (hx : x ∈ W.chosen z) :
    s.Allows A.plane x ∧ ∀ y ∈ layer A.plane I, ¬Meets A.plane x y := by
  obtain ⟨b,e⟩ := P.hole_info hz
  exact P.rule.fit _ b _ e x (allows_of_sub (W.legal z hz).1 _ hx)

theorem clean (hz : z ∈ P.slots) (hk : z' ∈ P.slots) (ne : z ≠ z')
    (hx : x ∈ W.chosen z) (hy : y ∈ W.chosen z') : ¬Meets A.plane x y := by
  obtain ⟨b,e⟩ := P.hole_info hz
  obtain ⟨c,d⟩ := P.hole_info hk
  exact P.rule.siblings _ b _ c _ _ e d (P.hole_ne hz hk ne) x y
    (allows_of_sub (W.legal z hz).1 _ hx) (allows_of_sub (W.legal z' hk).1 _ hy)

theorem layer_dis (hz : z ∈ P.slots) : Disjoint (layer A.plane I) (W.chosen z) :=
  disjoint_left.mpr fun _ hx hy => (W.ok hz hy).2 _ hx (meets_self _ _)

theorem separated : (↑P.slots : Set Hole).PairwiseDisjoint W.chosen :=
  fun _ hz _ hk ne => apart_of_clear fun _ hx _ hy => W.clean hz hk ne hx hy

theorem admissible : A.admissible s W.all := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact P.exposed_allowed h
    obtain ⟨z,hz,k⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨allowed_sub _ _ ((W.legal z hz).1 k),(W.ok hz k).1⟩
  · apply pack_join P.exposed_pack
    · intro i hi j hj ne
      obtain ⟨z,hz,k⟩ := mem_biUnion.mp hi
      obtain ⟨u,hu,l⟩ := mem_biUnion.mp hj
      by_cases h : z = u
      · subst u
        exact (W.legal z hz).2 _ k _ l ne
      · exact W.clean hz hu h k l
    · intro i hi j hj m
      obtain ⟨u,hu,l⟩ := mem_biUnion.mp hj
      exact (W.ok hu l).2 _ hi (meets_symm m)

variable (H : Hole → Prop)

/-- The large cavity, if present, contributes outside the record list. -/
def extra := (P.slots.filter H).biUnion W.chosen

def rest (z : Hole) := if H z then ∅ else W.chosen z

def contents (B : Bag) :=
  (chambers A.plane B.tuple).biUnion fun E => W.rest H (B,E)

def labels (B : Bag) := B.core ∪ W.contents H B

theorem extra_sub : W.extra H ⊆ W.all := by
  intro x hx
  obtain ⟨z,hz,v⟩ := mem_biUnion.mp hx
  exact W.in_all (mem_filter.mp hz).1 v

theorem designation (one : (P.slots.filter H).card ≤ 1) : W.extra H ∈ A.designations prev s := by
  refine mem_filter.mpr ⟨?_,(W.extra_sub H).trans W.admissible.1,
    packed_mono W.admissible.2 (W.extra_sub H)⟩
  rcases Nat.eq_zero_or_pos (P.slots.filter H).card with e|v
  · have eq : W.extra H = ∅ := by simp [extra,card_eq_zero.mp e]
    exact mem_insert.mpr (Or.inl eq)
  · obtain ⟨z,hz⟩ := card_pos.mp v
    have sub := (mem_filter.mp hz).1
    have eq : P.slots.filter H = {z} := eq_singleton_iff_unique_mem.mpr
      ⟨hz,fun y hy => card_le_one.mp one _ hy _ hz⟩
    have same : W.extra H = W.chosen z := by simp [extra,eq]
    obtain ⟨m,_,e,k⟩ := P.info sub
    rw [same]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨P.state z,
      mem_filter.mpr ⟨m,by rw [e]; exact k⟩,W.live _ sub⟩)

theorem rest_mem (hv : x ∈ W.rest H z) : ¬H z ∧ x ∈ W.chosen z := by
  unfold rest at hv
  split_ifs at hv with h
  · exact (notMem_empty _ hv).elim
  · exact ⟨h,hv⟩

theorem menu (hb : B ∈ P.forest) (he : E ∈ chambers A.plane B.tuple) :
    W.rest H (B,E) ∈ A.menu prev s B.tuple E := by
  have hz : (B,E) ∈ P.slots := mem_holes.mpr ⟨hb,mem_chambers.mp he⟩
  obtain ⟨m,o,e,k⟩ := P.info hz
  unfold rest
  split_ifs
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨P.state (B,E),
      mem_filter.mpr ⟨m,o,e,by rw [e]; exact k⟩,W.live _ hz⟩)

theorem contents_mem (hb : B ∈ P.forest) (hx : x ∈ W.contents H B) :
    ∃ E, (B,E) ∈ P.slots ∧ ¬ H (B,E) ∧ x ∈ W.chosen (B,E) := by
  obtain ⟨E,hE,v⟩ := mem_biUnion.mp hx
  exact ⟨E,mem_holes.mpr ⟨hb,mem_chambers.mp hE⟩,W.rest_mem H v⟩

theorem labels_sub (hb : B ∈ P.forest) : W.labels H B ⊆ W.all := by
  intro x hx
  rcases mem_union.mp hx with u|u
  · exact mem_union_left _ (P.core_sub hb u)
  obtain ⟨E,e,_,k⟩ := W.contents_mem H hb u
  exact W.in_all e k

theorem contents_dis (hb : B ∈ P.forest) :
    Disjoint (layer A.plane I) (W.contents H B) := by
  apply disjoint_left.mpr
  intro i hi xi
  obtain ⟨E,e,_,k⟩ := W.contents_mem H hb xi
  exact disjoint_left.mp (W.layer_dis e) hi k

theorem dis_extra (hb : B ∈ P.forest) : Disjoint (W.labels H B) (W.extra H) := by
  apply disjoint_left.mpr
  intro i hi k
  obtain ⟨z,hz,v⟩ := mem_biUnion.mp k
  obtain ⟨z0,zh⟩ := mem_filter.mp hz
  rcases mem_union.mp hi with m|m
  · exact disjoint_left.mp (W.layer_dis z0) (P.core_sub hb m) v
  obtain ⟨E,e,n,q⟩ := W.contents_mem H hb m
  have ne : (B,E) ≠ z := fun eq => n (eq.symm ▸ zh)
  exact disjoint_left.mp (W.separated e z0 ne) q v

theorem labels_available (hb : B ∈ P.forest) : W.labels H B ⊆ A.available s (W.extra H) := by
  intro x hx
  have u := W.labels_sub H hb hx
  exact mem_filter.mpr ⟨W.admissible.1 u,fun j hj =>
    W.admissible.2 _ u _ (W.extra_sub H hj)
      (fun eq => disjoint_left.mp (W.dis_extra H hb) hx (eq.symm ▸ hj))⟩

end Fill
end Layer
