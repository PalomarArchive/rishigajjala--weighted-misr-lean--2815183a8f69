module

public import Layer.Flood

@[expose] public section

/-! The infinite-grid predicates used by the table are equivalent, on
its input data, to operations on finite cells and finite stored names. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

namespace Grid
variable {p q' : Cell}

def seeds (D : Plane) (I : IDs) : Finset Cell :=
  (I ×ˢ I).image fun t => (right D t.1 false,right D t.2 true)

def finiteChambers (D : Plane) (I : IDs) : Finset (Finset Cell) :=
  ((seeds D I).filter fun p => p ∈ frame D ∧ Free D I p ∧
    home ∉ basin D I p).image (basin D I)

theorem basin_cavity (hp : p ∈ frame D) (f : Free D I p) (n : home ∉ basin D I p) :
    Cavity D I ↑(basin D I p) := by
  have h : Cavity D I {q | Reach D I p q} :=
    cavity_of_not_exterior f fun k => n ((reachable hp (home_mem _)).1 (Reach.symm k))
  refine ⟨n,p,f,?_⟩
  ext q
  refine ⟨fun k => spread_sound _ k,fun k => ?_⟩
  exact (reachable hp (cavity_near h k (Near.refl q))).1 k

theorem finite_cavity : Cavity D I E ↔ ∃ T ∈ finiteChambers D I, (T : Set Cell) = E := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,e⟩ := h.witness
    let p := (right D i false,right D j true)
    have ep : p ∈ E := by rw [e]; exact Reach.refl _ _ _
    have fp := cavity_near h ep (Near.refl _)
    have n : home ∉ basin D I p := fun k => h.1 ((h.mem_iff ep _).2 (spread_sound _ k))
    have m : p ∈ seeds D I := mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
    exact ⟨basin D I p,mem_image.mpr ⟨p,mem_filter.mpr ⟨m,fp,h.free ep,n⟩,rfl⟩,
      (basin_cavity fp (h.free ep) n).eq h (spread_start ..) ep⟩
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
    obtain ⟨_,v,k,n⟩ := mem_filter.mp hp
    exact basin_cavity v k n

theorem chambers_grid (D : Plane) (I : IDs) :
    chambers D I = (finiteChambers D I).image (fun S : Finset Cell => (S : Set Cell)) := by
  ext E
  rw [mem_chambers,finite_cavity,mem_image]

theorem exposed_grid (D : Plane) (I : IDs) : Exposed D I ↔
    ∀ i ∈ I, ∃ p ∈ basin D I home, ∃ q ∈ frame D, InBlock D i q ∧ Near q p := by
  constructor
  · intro h i hi
    obtain ⟨p,hp,q,hq,hn⟩ := h i hi
    exact ⟨p,(reachable (home_mem _) (block_near hq hn)).1 hp,
      q,block_near hq (Near.refl _),hq,hn⟩
  · intro h i hi
    obtain ⟨p,hp,q,_,hq,hn⟩ := h i hi
    exact ⟨p,spread_sound _ hp,q,hq,hn⟩

theorem inside_grid (D : Plane) (i : ℕ) (E : Set Cell) : Inside D i E ↔
    ∀ p ∈ frame D, InBlock D i p → p ∈ E :=
  ⟨fun h p _ => h p,fun h p v => h p (block_near v (Near.refl _)) v⟩

def restrictedMark (D : Plane) (s : State) (p : Cell) : Prop :=
  p ∈ s.region ∧ ∃ q ∈ frame D, Free D s.outside q ∧ q ∉ s.region ∧ Near p q

theorem mark_iff (v : InBlock D i p) :
    Marked D s.outside s.region p ↔ restrictedMark D s p := by
  constructor
  · rintro ⟨m,q,a,b,n⟩
    exact ⟨m,q,block_near v n,a,b,n⟩
  · rintro ⟨m,q,_,a,b,n⟩
    exact ⟨m,q,a,b,n⟩

theorem allows_grid (D : Plane) (s : State) (i : ℕ) :
    s.Allows D i ↔ Eligible D i ∧
      (∀ p ∈ frame D, InBlock D i p → p ∈ s.region) ∧
      (∀ j ∈ s.outside, ¬ Meets D i j) ∧
      ∀ p ∈ frame D, InBlock D i p → restrictedMark D s p → s.permission p = some i := by
  simp only [State.Allows,inside_grid]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h p _ v m => h p v ((mark_iff v).2 m),
    fun h p v m => h p (block_near v (Near.refl _)) v ((mark_iff v).1 m)⟩

def patch (D : Plane) (s : State) := (frame D).filter fun p => p ∈ s.region

def stamp (D : Plane) (s : State) :=
  (s.outside,patch D s,(frame D).image fun p => (p,s.permission p))

theorem patch_subset (hs : s.Valid D t) (hc : c.Valid D t) :
    patch D s ⊆ patch D c ↔ s.region ⊆ c.region := by
  constructor
  · intro sub p m
    rcases hc with rfl|⟨_,_,_,_,e⟩
    · exact Set.mem_univ _
    have fr : p ∈ frame D := by
      rcases hs with rfl|⟨_,_,_,_,h⟩
      · have u := sub (show home ∈ patch D outer from
          mem_filter.mpr ⟨home_mem D,Set.mem_univ _⟩)
        exact (e.1 (mem_filter.mp u).2).elim
      · exact cavity_near h m (Near.refl _)
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨fr,m⟩))).2
  · intro sub p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,sub (mem_filter.mp hp).2⟩

theorem patch_strict (hs : s.Valid D t) (hc : c.Valid D t) :
    patch D s ⊂ patch D c ↔ s.region ⊂ c.region :=
  and_congr (patch_subset hs hc) (not_congr (patch_subset hc hs))

theorem no_far_permissions (hs : s ∈ A.states) (n : p ∉ frame A.plane) :
    s.permission p = none := by
  rcases mem_insert.mp hs with rfl|h
  · rfl
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp (mem_filter.mp h).1
  obtain ⟨E,e,he⟩ := mem_biUnion.mp hv
  obtain ⟨u,_,rfl⟩ := mem_image.mp he
  have k : p ∉ marks A.plane (core v) E := fun m =>
    n (cavity_near (mem_chambers.mp e) ((mem_marks (mem_chambers.mp e) _).1 m).1 (Near.refl _))
  exact dite_eq_right k

theorem state_inj (A : Instance) : Set.InjOn (stamp A.plane) ↑A.states := by
  intro s hs c hc eq
  obtain ⟨t,w⟩ := Prod.mk.inj eq
  obtain ⟨r,v⟩ := Prod.mk.inj w
  have rs := state_valid hs
  have rc := state_valid hc
  have reg : s.region = c.region := Set.Subset.antisymm
    ((patch_subset rs rc).1 (subset_of_eq r)) ((patch_subset rc rs).1 (subset_of_eq r.symm))
  have perm : s.permission = c.permission := by
    funext p
    by_cases h : p ∈ frame A.plane
    · have a : (p,s.permission p) ∈ (frame A.plane).image (fun p => (p,c.permission p)) :=
        v ▸ (mem_image_of_mem (fun p => (p,s.permission p)) h)
      obtain ⟨q,_,e⟩ := mem_image.mp a
      obtain ⟨rfl,u⟩ := Prod.mk.inj e
      exact u.symm
    · exact (no_far_permissions hs h).trans (no_far_permissions hc h).symm
  cases s
  cases c
  simp only [State.mk.injEq]
  exact ⟨t,reg,perm⟩

end Grid
end Layer
