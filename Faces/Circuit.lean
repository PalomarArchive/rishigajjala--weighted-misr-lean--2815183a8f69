module

public import Faces.Sides

@[expose] public section

/-! A closed current within the chosen components or on two marked
sides can have only one behavior on edges of the first side whose
outside cell has access to the exterior. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {v : Cell} {a : Bool} {M Z : IDs} {s t : Side} {f : Current} {P : Cell → ℤ}

structure Scene (D : Plane) (Z : IDs) : Prop where
  eligible : ∀ i ∈ Z, Eligible D i
  packed : Packed D Z
  exposed : Exposed D Z

theorem Scene.mono (h : Scene D Z) (k : I ⊆ Z) : Scene D I :=
  ⟨fun _ hi => h.eligible _ (k hi),packed_mono h.packed k,h.exposed.mono k⟩

def Avoid (D : Plane) (I J : IDs) : Prop := ∀ i ∈ I, ∀ j ∈ J, ¬Contact D i j

theorem Avoid.symm (h : Avoid D I J) : Avoid D J I :=
  fun _ hj _ hi x => h _ hi _ hj (contact_symm x)

def ClearCorners (D : Plane) (M I : IDs) : Prop :=
  ∀ i ∈ M, ∀ v, Corner D i v → ¬HasVertex D I v

theorem Avoid.clearCorners (h : Avoid D M I) (he : ∀ i ∈ M, Eligible D i) :
    ClearCorners D M I := by
  rintro i hi v hv ⟨j,hj,hv'⟩
  exact h _ hi _ hj ((hv.vertex (he _ hi)).contact hv')

theorem Scene.exterior (σ : Scene D Z) (hK : K ⊆ Z) (hI : I ⊆ Z)
    (sep : Disjoint I K) (clear : ClearCorners D K I) (hi : i ∈ I)
    (vp : InBlock D i p) : p ∈ Exterior D K := by
  have free (x : Cell) (vx : InBlock D i x) : Free D K x :=
    free_of_packed σ.packed (hI hi) hK (disjoint_left.mp sep hi) vx
  obtain ⟨y,hy,x,vx,e⟩ := σ.exposed _ (hI hi)
  have y0 := exterior_mono hy hK
  have h : Reach D K x y := by
    by_contra n
    obtain ⟨v,cx,_,j,hj,_,_,_,cj,_⟩ := pinch (free _ vx) (exterior_free y0) e n
    exact clear _ hj _ cj ⟨i,hi,cx.vertex vx⟩
  exact (Reach.trans y0 h.symm).trans (block_reach vx vp free)

def Track (D : Plane) (K : IDs) (s t : Side) (v : Cell) (a : Bool) : Prop :=
  Within D K v a ∨ OnWall D s v a ∨ OnWall D t v a

structure Setting (D : Plane) (M K : IDs) (s t : Side) : Prop where
  scene : Scene D (M ∪ K)
  sep : Disjoint M K
  first : s.1 ∈ M
  last : t.1 ∈ M
  diff : s ≠ t

namespace Setting
variable (σ : Setting D M K s t)

include σ

theorem boundary {u : Side} (hu : u.1 ∈ M) (w : OnWall D u v a) :
    (InBlock D u.1 v ∧ ¬InBlock D u.1 (down v (!a))) ∨
    (InBlock D u.1 (down v (!a)) ∧ ¬InBlock D u.1 v) :=
  w.adjacent (σ.scene.eligible _ (mem_union_left _ hu))

theorem point (h : Track D K s t v a) :
    ¬Free D (M ∪ K) v ∨ ¬Free D (M ∪ K) (down v (!a)) := by
  have any {j : ℕ} (hj : j ∈ M ∪ K) (occ : InBlock D j v ∨ InBlock D j (down v (!a))) :
      ¬Free D (M ∪ K) v ∨ ¬Free D (M ∪ K) (down v (!a)) :=
    occ.imp (fun e f => f _ hj e) (fun e f => f _ hj e)
  rcases h with w|w|w
  · obtain ⟨i,hi,hv⟩ := w.adjacent fun i hi => σ.scene.eligible _ (mem_union_right _ hi)
    exact any (mem_union_right _ hi) hv
  · exact any (mem_union_left _ σ.first) ((σ.boundary σ.first w).imp And.left And.left)
  · exact any (mem_union_left _ σ.last) ((σ.boundary σ.last w).imp And.left And.left)

theorem not_inside (h : Track D K s t v a) (hi : InBlock D s.1 v)
    (ho : InBlock D s.1 (down v (!a))) : False := by
  have eq {j : ℕ} (hj : j ∈ M ∪ K) (occ : InBlock D j v ∨ InBlock D j (down v (!a))) :
      j = s.1 := occ.elim
    (fun p => packed_unique σ.scene.packed hj (mem_union_left _ σ.first) p hi)
    (fun p => packed_unique σ.scene.packed hj (mem_union_left _ σ.first) p ho)
  rcases h with w|w|w
  · obtain ⟨i,ih,vh⟩ := w.adjacent fun i h => σ.scene.eligible _ (mem_union_right _ h)
    exact disjoint_left.mp σ.sep σ.first ((eq (mem_union_right _ ih) vh) ▸ ih)
  · rcases σ.boundary σ.first w with r|r
    · exact r.2 ho
    · exact r.2 hi
  · rcases σ.boundary σ.last w with r|r
    · have e := eq (mem_union_left _ σ.last) (Or.inl r.1)
      exact r.2 (e.symm ▸ ho)
    · have e := eq (mem_union_left _ σ.last) (Or.inr r.1)
      exact r.2 (e.symm ▸ hi)

theorem unvisited (w : OnWall D s v a)
    (h : Free D (M ∪ K) v ∨ Free D (M ∪ K) (down v (!a))) :
    ¬(Within D K v a ∨ OnWall D t v a) := by
  have adj := σ.boundary σ.first w
  have eq {j : ℕ} (hj : j ∈ M ∪ K) (occ : InBlock D j v ∨ InBlock D j (down v (!a))) :
      j = s.1 := by
    rcases occ with x|x
    · rcases adj with r|r
      · exact packed_unique σ.scene.packed hj (mem_union_left _ σ.first) x r.1
      · exact (h.elim (fun e => e j hj x) (fun e => e _ (mem_union_left _ σ.first) r.1)).elim
    · rcases adj with r|r
      · exact (h.elim (fun e => e _ (mem_union_left _ σ.first) r.1) (fun e => e j hj x)).elim
      · exact packed_unique σ.scene.packed hj (mem_union_left _ σ.first) x r.1
  rintro (r|r)
  · obtain ⟨i,ih,vh⟩ := r.adjacent fun i h => σ.scene.eligible _ (mem_union_right _ h)
    exact disjoint_left.mp σ.sep σ.first ((eq (mem_union_right _ ih) vh) ▸ ih)
  · have he := eq (mem_union_left _ σ.last) ((σ.boundary σ.last r).imp And.left And.left)
    exact σ.diff (w.same r (σ.scene.eligible _ (mem_union_left _ σ.first)) he.symm)

theorem potential_out (hf : Supported (Track D K s t) f) (hd : Dual f P)
    (hp : p ∈ Exterior D (M ∪ K)) : P home = P p := by
  apply Reach.eq_of_constant hp
  intro x y hx hy e
  apply hd.constant (Free D (M ∪ K)) _ hx hy e
  exact fun v a h1 h2 => by_contra fun n =>
    (σ.point (hf _ _ n)).elim (fun k => k h1) (fun k => k h2)

theorem potential_in (hf : Supported (Track D K s t) f) (hd : Dual f P)
    (hp : InBlock D s.1 p) (hq : InBlock D s.1 q) : P p = P q := by
  apply block_connected hp hq
  intro x y hx hy e
  apply hd.constant (InBlock D s.1) _ hx hy e
  exact fun v a h1 h2 => by_contra fun n => σ.not_inside (hf _ _ n) h1 h2

theorem potential_wall (hf : Supported (Track D K s t) f) (hd : Dual f P)
    (hp : InBlock D s.1 p) (w : OnWall D s v a)
    (h : v ∈ Exterior D (M ∪ K) ∨ down v (!a) ∈ Exterior D (M ∪ K)) :
    f v a = 0 ↔ P home = P p := by
  rw [←hd v a]
  rcases h with e|e <;> rcases σ.boundary σ.first w with r|r
  · exact (exterior_free e _ (mem_union_left _ σ.first) r.1).elim
  · rw [←σ.potential_out hf hd e,σ.potential_in hf hd r.1 hp]
  · rw [←σ.potential_out hf hd e,σ.potential_in hf hd r.1 hp,eq_comm]
  · exact (exterior_free e _ (mem_union_left _ σ.first) r.1).elim

end Setting
end Faces
