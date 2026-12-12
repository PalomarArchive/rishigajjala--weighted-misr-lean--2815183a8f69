module

public import Separator.Cover

@[expose] public section

/-!
# Following an intersection component through the tiling

The rectangles in the tested component need not have grid endpoints.
For each rectangle, two axis-parallel intervals connect the faces meeting
it. Intersecting rectangles have a common incident face.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short.Tile

variable {F D : Finset Box} {Q T A B : Box} {R : Rect} {C : Ids}

private theorem same_color (dense : Dense Q F) (fit : T.within Q)
    (c : Box → Prop)
    (agree : ∀ A ∈ F, T.meets A → ∀ B ∈ F, T.meets B → Contact A B → (c A ↔ c B))
    (ha : A ∈ F) (ma : T.meets A) (hb : B ∈ F) (mb : T.meets B) :
    c A ↔ c B := by
  obtain ⟨x,y,hxy,a⟩ := ma
  obtain ⟨u,v,huv,b⟩ := mb
  have huy : T.hit u y := ⟨huv.1,hxy.2⟩
  obtain ⟨M,hm,m⟩ := cover_point dense fit huy
  let H := F.filter fun P => T.meets P ∧ Closed P.Y y
  let V := F.filter fun P => T.meets P ∧ Closed P.X u
  have mid := meet_at huy m
  have hmH : M ∈ H := mem_filter.mpr ⟨hm,mid,m.2⟩
  have hmV : M ∈ V := mem_filter.mpr ⟨hm,mid,m.1⟩
  have haH : A ∈ H := mem_filter.mpr ⟨ha,meet_at hxy (point_of_hit a),(point_of_hit a).2⟩
  have hbV : B ∈ V := mem_filter.mpr ⟨hb,meet_at huv (point_of_hit b),(point_of_hit b).1⟩
  have first : c A ↔ c M := by
    refine along H Box.X T.X ?_ c ?_ x u hxy.1 huv.1 haH hmH (point_of_hit a).1 m.1
    · intro z hz
      have hzy : T.hit z y := ⟨hz,hxy.2⟩
      obtain ⟨W,hw,p⟩ := cover_point dense fit hzy
      exact ⟨W,mem_filter.mpr ⟨hw,meet_at hzy p,p.2⟩,p.1⟩
    intro U hU W hW z uz wz
    obtain ⟨hu,mu,uy⟩ := mem_filter.mp hU
    obtain ⟨hw,mw,wy⟩ := mem_filter.mp hW
    exact agree U hu mu W hw mw (contact_at (x := z) (y := y) ⟨uz,uy⟩ ⟨wz,wy⟩)
  apply first.trans
  refine along V Box.Y T.Y ?_ c ?_ y v hxy.2 huv.2 hmV hbV m.2 (point_of_hit b).2
  · intro z hz
    have huz : T.hit u z := ⟨huv.1,hz⟩
    obtain ⟨W,hw,p⟩ := cover_point dense fit huz
    exact ⟨W,mem_filter.mpr ⟨hw,meet_at huz p,p.1⟩,p.2⟩
  intro U hU W hW z uz wz
  obtain ⟨hu,mu,ux⟩ := mem_filter.mp hU
  obtain ⟨hw,mw,wx⟩ := mem_filter.mp hW
  exact agree U hu mu W hw mw (contact_at (x := u) (y := z) ⟨ux,uz⟩ ⟨wx,wz⟩)

def incident (F : Finset Box) (R : Rect) (C : Ids) :=
  F.filter fun T => ∃ i ∈ C, (R i).meets T

theorem incident_joined (dense : Dense Q F) (fit : ∀ i ∈ C, (R i).within Q)
    (conn : Net.Connected (fun i j => (R i).meets (R j)) C) :
    Joined (incident F R C) := by
  intro c agree X hx Y hy
  let d (i : ℕ) := ∃ T ∈ F, (R i).meets T ∧ c T
  have same : ∀ i ∈ C, ∀ T ∈ F, (R i).meets T → (d i ↔ c T) := by
    intro i hi T ht m
    constructor
    · rintro ⟨A,ha,ma,ca⟩
      have link : ∀ B ∈ F, (R i).meets B → B ∈ incident F R C :=
        fun B hb mb => mem_filter.mpr ⟨hb,i,hi,mb⟩
      exact (same_color dense (fit i hi) c
        (fun A ha ma B hb mb => agree A (link A ha ma) B (link B hb mb)) ha ma ht m).mp ca
    exact fun ct => ⟨T,ht,m,ct⟩
  have adj : ∀ i ∈ C, ∀ j ∈ C, (R i).meets (R j) → (d i ↔ d j) := by
    rintro i hi j hj ⟨x,y,h1,h2⟩
    obtain ⟨W,hw,w⟩ := cover_point dense (fit i hi) h1
    exact (same i hi W hw (meet_at h1 w)).trans (same j hj W hw (meet_at h2 w)).symm
  obtain ⟨hx',i,hi,mx⟩ := mem_filter.mp hx
  obtain ⟨hy',j,hj,my⟩ := mem_filter.mp hy
  exact (same i hi X hx' mx).symm.trans ((conn d adj _ hi _ hj).trans (same j hj Y hy' my))

theorem contained (safe : ∀ i ∈ C, Survives D (R i))
    (conn : Net.Connected (fun i j => (R i).meets (R j)) C)
    (ht : T ∈ D) (ht' : T ∈ incident F R C) : ∀ i ∈ C, (R i).meets T := by
  obtain ⟨_,v,hv,mv⟩ := mem_filter.mp ht'
  have along : ∀ i ∈ C, ∀ j ∈ C, (R i).meets (R j) →
      ((R i).within T ↔ (R j).within T) := by
    intro i hi j hj meet
    obtain ⟨x,y,hx,hy⟩ := meet
    constructor
    · exact fun fit => safe j hj T ht ⟨x,y,hy,bhup fit hx⟩
    exact fun fit => safe i hi T ht ⟨x,y,hx,bhup fit hy⟩
  intro i hi
  have sub := (conn (fun j => (R j).within T) along v hv i hi).mp (safe v hv T ht mv)
  exact meetUp (brefl _) sub (meetSelf _)

end Short.Tile
