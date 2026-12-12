module

public import Layer.Basic

@[expose] public section

/-! The finite state list covers all restrictions needed by replacement.
The number of states depends polynomially on the number of labels for
each fixed ranking bound. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


theorem mem_chambers : E ∈ chambers D I ↔ Cavity D I E := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,hi,j,hj,e⟩ := h.witness
  exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,e.symm⟩

theorem chambers_card (D : Plane) (I : IDs) : (chambers D I).card ≤ I.card^2 :=
  (card_filter_le _ _).trans (card_image_le.trans (by rw [card_product,pow_two]))

theorem mem_marks (e : Cavity D I E) (p : Cell) :
    p ∈ marks D I E ↔ Marked D I E p := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hx := e.bounds h.1 false
  have hy := e.bounds h.1 true
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hx.1,hx.2.le⟩,mem_Icc.mpr ⟨hy.1,hy.2.le⟩⟩

theorem marks_card (h : Cavity D I E) : (marks D I E).card ≤ 16 * I.card := by
  obtain ⟨P,hp,b⟩ := h.marked_size
  exact (card_le_card (fun p v => (hp p).2 ((mem_marks h p).1 v))).trans b

theorem outer_mem (A : Instance) : outer ∈ A.states := mem_insert_self _ _

theorem state_valid (h : s ∈ A.states) : s.Valid A.plane A.t := by
  rcases mem_insert.mp h with e|e
  · exact Or.inl e
  · exact (mem_filter.mp e).2

theorem level_lt (ha : c ∈ A.states) (lt : c.region ⊂ s.region) : A.level c < A.level s := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨m,k⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,lt_trans k lt⟩
  · intro bad
    have e := (mem_filter.mp (bad (mem_filter.mpr ⟨ha,lt⟩))).2
    exact lt_irrefl _ e

def stateBound (n t : ℕ) :=
  let b := bagBound t + 1
  n^b * (b^2 * (n+1)^(16*b)) + 1

theorem states_card (A : Instance) : A.states.card ≤ stateBound A.input.card A.t := by
  let b := A.width+1
  let n := A.input.card
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_filter_le _ _).trans
  have eq : (names A.input b).card = n^b := names_card _ _
  change _ ≤ n^b * (b^2 * (n+1)^(16*b))
  rw [←eq]
  apply card_cover
  intro v hv
  have h : (core v).card ≤ b := core_card _
  have bound := (chambers_card A.plane (core v)).trans (Nat.pow_le_pow_left h 2)
  apply le_trans (b := (chambers A.plane (core v)).card * (n+1)^(16*b))
  · apply card_cover
    intro R hr
    apply card_image_le.trans
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe]
    have e := (marks_card (mem_chambers.mp hr)).trans (Nat.mul_le_mul_left _ h)
    exact (Nat.pow_le_pow_left (options_card A.input) _).trans
      (Nat.pow_le_pow_right (by omega) e)
  · exact Nat.mul_le_mul_right _ bound

def restricted (U : IDs) (u : Option ℕ) := if u ∈ options U then u else none

theorem restricted_mem (U : IDs) (u : Option ℕ) : restricted U u ∈ options U := by
  unfold restricted
  split_ifs with h
  · exact h
  · exact none_mem _

def canonical (A : Instance) (s : State) : State :=
  let P := marks A.plane s.outside s.region
  ⟨s.outside,s.region,permitted P (fun p => restricted A.input (s.permission p.val))⟩

theorem canonical_allows (e : Cavity A.plane s.outside s.region)
    (h : s.Allows A.plane i) (hi : i ∈ A.input) : (canonical A s).Allows A.plane i := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro p m q
  have z := (mem_marks e _).2 q
  simp only [canonical,permitted,dite_eq_left z,restricted,h.2.2.2 _ m q,ite_eq_left (some_mem hi)]

theorem original_allows (h : (canonical A s).Allows A.plane i) : s.Allows A.plane i := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro p m q
  have e := h.2.2.2 _ m q
  simp only [canonical,permitted,restricted] at e
  split_ifs at e
  exact e

theorem canonical_state (hs : s.Valid A.plane A.t) (sub : s.outside ⊆ A.input)
    (e : Cavity A.plane s.outside s.region) : canonical A s ∈ A.states := by
  rcases hs with rfl|⟨el,hp,he,bd,ev⟩
  · obtain ⟨x,hx⟩ := e.obstacles
    exact (notMem_empty _ hx).elim
  refine mem_insert_of_mem (mem_filter.mpr ⟨?_,Or.inr ⟨el,hp,he,bd,ev⟩⟩)
  obtain ⟨v,hv,k⟩ := pad (b := A.width+1) sub e.obstacles bd
  refine mem_biUnion.mpr ⟨v,hv,?_⟩
  rw [k]
  refine mem_biUnion.mpr ⟨s.region,mem_chambers.mpr ev,?_⟩
  exact mem_image.mpr ⟨fun p => restricted A.input (s.permission p.val),
    Fintype.mem_piFinset.mpr (fun _ => restricted_mem _ _),rfl⟩

theorem finite_children (hs : s ∈ A.states) (hi : A.admissible s I)
    (vf : Faces.Valid A.plane (layer A.plane I) A.t F) :
    ∃ child, Replacements A.plane I s A.t F child ∧
      ∀ B ∈ F, ∀ E, Cavity A.plane B.tuple E → child B E ∈ A.states := by
  obtain ⟨f,rep⟩ := replacementTheorem _ _ _ _ _ (state_valid hs)
    (allows_of_sub hi.1) hi.2 vf
  have iu := hi.1.trans (allowed_sub A s)
  have cav (B) (hb : B ∈ F) (E) (e : Cavity A.plane B.tuple E) :
      Cavity A.plane (f B E).outside (f B E).region := by
    obtain ⟨_,x,y,_⟩ := rep.states B hb E e
    rw [x,y]
    exact e
  let child (B E) := canonical A (f B E)
  have live (B) (hb : B ∈ F) (E) (e : Cavity A.plane B.tuple E) : child B E ∈ A.states := by
    obtain ⟨v,x,_,_⟩ := rep.states B hb E e
    apply canonical_state v _ (cav _ hb _ e)
    rw [x]
    exact (vf.body _ hb).2.2.2.1.trans ((layer_subset _ _).trans iu)
  refine ⟨child,?_,live⟩
  refine ⟨rep.layerExposed,rep.nonempty,rep.covered,?_,?_,?_,?_⟩
  · intro B hb E e
    exact ⟨state_valid (live _ hb _ e),(rep.states B hb E e).2⟩
  · intro B hb E e i h v
    exact canonical_allows (cav B hb E e) (rep.original B hb E e i h v) (iu h)
  · intro B hb E e i h
    exact rep.fit B hb E e i (original_allows h)
  · intro B hb C hc E G e z ne i j x y
    exact rep.siblings B hb C hc E G e z ne i j (original_allows x) (original_allows y)

end Layer
