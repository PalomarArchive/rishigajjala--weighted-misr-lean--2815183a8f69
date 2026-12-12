module

public import Faces.Append

@[expose] public section

/-! Add any number of pairwise separated child problems to a base
forest, keeping their original incoming slots. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {X Y Z M : IDs} {u v : Option Side} {t h l : ℕ} {F H : Forest} {U V : Finset IDs}

theorem Islands.mono (σ : Islands D Z M U) (sub : V ⊆ U) : Islands D Z M V :=
  ⟨σ.scene,σ.marked,fun _ a => σ.sub _ (sub a),fun _ a => σ.sep _ (sub a),
    fun _ a => σ.nonempty _ (sub a),fun _ a => σ.conn _ (sub a),
    fun _ a _ b => σ.apart _ (sub a) _ (sub b)⟩

theorem Islands.rest (σ : Islands D Z M U) (hi : I ∈ U) (sub : V ⊆ U)
    (n : I ∉ V) : Avoid D I (V.biUnion id) := by
  intro i vi j hj e
  obtain ⟨J,hj,vj⟩ := mem_biUnion.mp hj
  exact σ.apart _ hi _ (sub hj) (fun eq => n (eq.symm ▸ hj)) _ vi _ vj e

theorem Islands.union_subset (σ : Islands D Z M U) : U.biUnion id ⊆ Z := by
  intro x hx
  obtain ⟨I,hi,vx⟩ := mem_biUnion.mp hx
  exact σ.sub _ hi vx

theorem Attaches.widen (a : Attaches D X u F Y v l)
    (x : Built D X u t h F) (new : Built D (X ∪ I) u t h H) (sub : F ⊆ H)
    (sep : Disjoint Y I) (avoid : Avoid D Y I) :
    Attaches D (X ∪ I) u H Y v l := by
  constructor
  · apply disjoint_left.mpr
    intro i hi hy
    apply disjoint_left.mp a.disjoint _ hy
    rcases mem_union.mp hi with k|k
    · exact mem_union_left _ ((mem_union.mp k).resolve_right (disjoint_left.mp sep hy))
    · exact mem_union_right _ k
  · exact a.parent.trans subset_union_left
  · intro i hi j hj c
    apply a.touches i hi j _ c
    rcases mem_union.mp hj with k|k
    · exact mem_union_left _ ((mem_union.mp k).resolve_right fun z => avoid _ hi _ z c)
    · exact mem_union_right _ k
  · intro B hb j hj p
    obtain ⟨C,hc,m⟩ := (x.covers j).1 (a.parent p)
    rw [new.unique _ hb _ (sub hc) _ hj m]
    exact a.height _ hc _ m p

theorem Built.merge (x : Built D X u t h F)
    (σ : Islands D Z (X ∪ port u) U)
    (ready : ∀ Y ∈ U, ∃ v l H, Built D Y v t l H ∧ l ≤ h ∧ Attaches D X u F Y v l) :
    ∃ H, F ⊆ H ∧ Built D (X ∪ U.biUnion id) u t h H := by
  induction U using Finset.induction_on with
  | empty => exact ⟨F,Subset.rfl,by simpa using x⟩
  | @insert Y U n ih =>
    have sub : U ⊆ insert Y U := subset_insert _ _
    obtain ⟨H,fh,hb⟩ := ih (σ.mono sub) (fun i hi => ready _ (sub hi))
    have hy := mem_insert_self Y U
    obtain ⟨v,l,G,gy,le,att⟩ := ready _ hy
    have av := σ.rest hy sub n
    have dj := av.disjoint (σ.scene.mono (σ.sub _ hy)).eligible
    have a := att.widen x hb fh dj av
    have inc : X ∪ U.biUnion id ∪ Y ∪ port u ⊆ Z := by
      have xx := subset_union_left.trans σ.marked
      have pp := subset_union_right.trans σ.marked
      exact union_subset (union_subset (union_subset xx (σ.mono sub).union_subset)
        (σ.sub _ hy)) pp
    have ans := hb.append gy le a (σ.scene.mono inc)
    refine ⟨H ∪ G,fh.trans subset_union_left,?_⟩
    rw [biUnion_insert,id,union_comm Y,←union_assoc]
    exact ans

end Faces
