module

public import Faces.Pinch

@[expose] public section

/-! The complement of a cavity is accessible from infinity after its
contents become the only obstacles. The exposed layer cuts off exactly
the same cells from the exterior as the full packing. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {s : State} {t : ℕ}

theorem exterior_empty (D : Plane) (p : Cell) : p ∈ Exterior D ∅ :=
  grid_induction (· ∈ Exterior D ∅)
    (fun _ _ e h => exterior_step h e (by simp [Free])) (exterior_home _ _) p

theorem Cavity.obstacles (hE : Cavity D I E) : I.Nonempty := by
  by_contra no
  rw [not_nonempty_iff_eq_empty.mp no] at hE
  obtain ⟨p,hp⟩ := hE.nonempty
  exact hE.not_exterior hp (exterior_empty _ _)

theorem Exterior.transport (hp : p ∈ Exterior D J)
    (h : ∀ x ∈ Exterior D J, Free D I x) : p ∈ Exterior D I := by
  have step (x y : Cell) (f : Free D J y) (e : Step x y)
      (hx : x ∈ Exterior D J ∧ x ∈ Exterior D I) :
      y ∈ Exterior D J ∧ y ∈ Exterior D I :=
    let hy := exterior_step hx.1 e f
    ⟨hy,exterior_step hx.2 e (h y hy)⟩
  have hr : Reach D J home p := hp
  exact ((hr (fun x => x ∈ Exterior D J ∧ x ∈ Exterior D I)
    (fun x y a b e => ⟨step x y b e,step y x a e.symm⟩)).mp
    ⟨exterior_home _ _,exterior_home _ _⟩).2

theorem exterior_outside (hE : Cavity D J E) (he : Exposed D J)
    (hb : ∀ x, x ∉ E → Free D I x) (hp : p ∉ E) : p ∈ Exterior D I := by
  have ext (q : Cell) (hq : q ∈ Exterior D J) : q ∈ Exterior D I :=
    Exterior.transport hq fun x hx => hb x fun h => hE.not_exterior h hx
  have wall (x : Cell) (hx : ¬Free D J x) : x ∈ Exterior D I := by
    obtain ⟨j,hj,vx⟩ := occupied hx
    have free (y : Cell) (hy : InBlock D j y) : Free D I y :=
      hb y fun h => hE.free h _ hj hy
    obtain ⟨z,hz,y,hy,hn⟩ := he j hj
    obtain ⟨s1,s2⟩ := between_step hn
    have mid : (y.1,z.2) ∉ E :=
      fun h => hE.not_exterior (hE.step h s2 (exterior_free hz)) hz
    have ey := exterior_step (exterior_step (ext z hz) s2.symm (hb _ mid)) s1.symm (free _ hy)
    exact Reach.trans ey (block_reach hy vx free)
  have step (x y : Cell) (e : Step x y)
      (hx : x ∉ E → x ∈ Exterior D I) (hy : y ∉ E) : y ∈ Exterior D I := by
    by_cases f : Free D J y
    · exact exterior_step (hx (fun h => hy (hE.step h e f))) e (hb y hy)
    · exact wall y f
  exact grid_induction (fun x => x ∉ E → x ∈ Exterior D I)
    step (p := home) (fun _ => exterior_home _ _) _ hp

theorem State.Valid.exterior (hs : s.Valid D t) (hI : ∀ i ∈ I, s.Allows D i)
    (hp : p ∉ s.region) : p ∈ Exterior D I := by
  rcases hs with rfl|⟨_,_,he,_,hE⟩
  · exact (hp (Set.mem_univ _)).elim
  · exact exterior_outside hE he (fun x hx i hi h => hx ((hI i hi).2.1 _ h)) hp

theorem State.Valid.occupied_outside (hs : s.Valid D t) (hi : i ∈ s.outside)
    (hb : InBlock D i p) : p ∉ s.region := by
  rcases hs with rfl|⟨_,_,_,_,hE⟩
  · have : i ∈ (∅ : IDs) := hi
    exact (notMem_empty i this).elim
  · exact fun h => hE.free h _ hi hb

theorem layer_subset (D : Plane) (I : IDs) : layer D I ⊆ I := filter_subset _ _

theorem layer_exposed (D : Plane) (I : IDs) : Exposed D (layer D I) := by
  intro i hi
  obtain ⟨p,hp,ht⟩ := (mem_filter.mp hi).2
  exact ⟨p,exterior_mono hp (layer_subset D I),ht⟩

theorem exterior_layer (hp : p ∈ Exterior D (layer D I)) : p ∈ Exterior D I := by
  have step (x y : Cell) (f : Free D (layer D I) y) (e : Step x y)
      (hx : x ∈ Exterior D I) : y ∈ Exterior D I := by
    apply exterior_step hx e
    intro i hi h
    exact f i (mem_filter.mpr ⟨hi,x,hx,y,h,e.1.symm⟩) h
  have h : Reach D (layer D I) home p := hp
  exact (h _ fun x y a b e => ⟨step x y b e,step y x a e.symm⟩).mp (exterior_home _ _)

theorem layer_nonempty (hel : ∀ i ∈ I, Eligible D i) (hI : I.Nonempty) :
    (layer D I).Nonempty := by
  obtain ⟨i,hi⟩ := hI
  obtain ⟨p,vp⟩ := block_exists (hel _ hi)
  by_contra no
  have emp := not_nonempty_iff_eq_empty.mp no
  have hx : p ∈ Exterior D (layer D I) := by rw [emp]; exact exterior_empty _ _
  exact exterior_free (exterior_layer hx) _ hi vp

theorem layer_covered (hel : ∀ i ∈ I, Eligible D i) (hp : Packed D I)
    (hi : i ∈ I) (n : i ∉ layer D I) :
    ∃ E, Cavity D (layer D I) E ∧ Inside D i E := by
  obtain ⟨p,vp⟩ := block_exists (hel _ hi)
  have f : ∀ x, InBlock D i x → Free D (layer D I) x :=
    fun x => free_of_packed hp hi (layer_subset ..) n
  have hx : p ∉ Exterior D (layer D I) :=
    fun h => exterior_free (exterior_layer h) _ hi vp
  obtain ⟨E,hE,hq⟩ := cavity_exists (f _ vp) hx
  exact ⟨E,hE,hE.block hq vp f⟩

theorem layer_strict (hs : s.Valid D t) (hI : ∀ i ∈ I, s.Allows D i)
    (hE : Cavity D (layer D I) E) : E ⊂ s.region := by
  constructor
  · intro x hx
    by_contra no
    exact hE.not_exterior hx (exterior_mono (hs.exterior hI no) (layer_subset ..))
  · intro k
    obtain ⟨i,hi⟩ := hE.obstacles
    have a := hI i (layer_subset _ _ hi)
    obtain ⟨p,hp⟩ := block_exists a.1
    exact hE.free (k (a.2.1 _ hp)) _ hi hp

end Faces
