module

public import Faces.Built

@[expose] public section

/-! Merge one solved subproblem with its parent, preserving the exact
cavity and frame conditions of the entire forest. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {X Y : IDs} {u v : Option Side} {t h l : ℕ} {F H : Forest} {B C : Bag}

theorem Built.append (x : Built D X u t h F) (y : Built D Y v t l H)
    (le : l ≤ h) (a : Attaches D X u F Y v l)
    (σ : Scene D (X ∪ Y ∪ port u)) : Built D (X ∪ Y) u t h (F ∪ H) := by
  have eq : X ∪ port u ∪ (Y ∪ port v) = X ∪ Y ∪ port u := by
    ext i
    simp only [mem_union]
    have m : i ∈ port v → i ∈ X := fun z => a.parent z
    tauto
  have pieces := split_pieces a.split eq σ.eligible σ.packed σ.exposed
  have separate (i) (hi : i ∈ X ∪ port u) (hj : i ∈ Y) : False :=
    disjoint_left.mp a.disjoint hi hj
  have outside : Disjoint (X ∪ Y) (port u) := disjoint_union_left.mpr
    ⟨x.sep,Disjoint.mono_right subset_union_right a.disjoint.symm⟩
  constructor
  · exact outside
  · intro i
    simp only [mem_union,x.covers,y.covers]
    aesop
  · intro B hb C hc i hi hj
    rcases mem_union.mp hb with b|b <;> rcases mem_union.mp hc with c|c
    · exact x.unique _ b _ c _ hi hj
    · exact (separate _ (mem_union_left _ (x.in_core b hi)) (y.in_core c hj)).elim
    · exact (separate _ (mem_union_left _ (x.in_core c hj)) (y.in_core b hi)).elim
    · exact y.unique _ b _ c _ hi hj
  · intro B hb
    rcases mem_union.mp hb with b|b
    · obtain ⟨ne,c,k,sub,s⟩ := x.body _ b
      exact ⟨ne,c,k,sub.trans pieces.left.sub,s⟩
    · obtain ⟨ne,c,k,sub,s⟩ := y.body _ b
      exact ⟨ne,c,k.trans_le le,sub.trans pieces.right.sub,s⟩
  · intro B hb C hc ne ord i hi j hj c
    rcases mem_union.mp hb with b|b <;> rcases mem_union.mp hc with k|k
    · exact x.contacts _ b _ k ne ord _ hi _ hj c
    · exact (not_lt.mpr ord (a.cross x y k b hj hi (contact_symm c)).1).elim
    · exact a.cross x y b k hi hj c
    · exact y.contacts _ b _ k ne ord _ hi _ hj c
  · intro E
    constructor
    · intro e
      rcases pieces.all _ e with k|k
      · obtain ⟨B,hb,c⟩ := (x.cavities _).1 k
        exact ⟨B,mem_union_left _ hb,c⟩
      · obtain ⟨B,hb,c⟩ := (y.cavities _).1 k
        exact ⟨B,mem_union_right _ hb,c⟩
    · rintro ⟨B,hb,e⟩
      rcases mem_union.mp hb with b|b
      · exact pieces.left.old _ (x.old b e)
      · exact pieces.right.old _ (y.old b e)
  · intro B hb E e i hi f
    rcases mem_union.mp hb with b|b
    · exact x.frame _ b _ e _ (pieces.left.frame _ (x.old b e) _ hi f) f
    · exact y.frame _ b _ e _ (pieces.right.frame _ (y.old b e) _ hi f) f
  · intro B hb C hc E G e g p hp q hq r
    rcases mem_union.mp hb with b|b <;> rcases mem_union.mp hc with c|c
    · exact x.separated _ b _ c _ _ e g _ hp _ hq r
    · exact (pieces.sep _ _ (x.old b e) (y.old c g) _ hp _ hq r).elim
    · exact (pieces.sep _ _ (x.old c g) (y.old b e) _ hq _ hp r.symm).elim
    · exact y.separated _ b _ c _ _ e g _ hp _ hq r
  · intro B hb C hc i hi hv
    rcases mem_union.mp hb with b|b <;> rcases mem_union.mp hc with c|c
    · exact x.ports _ b _ c _ hi hv
    · exact (separate _ (x.in_port b hv) (y.in_core c hi)).elim
    · have mem := (mem_union.mp (y.in_port b hv)).resolve_left fun e =>
        separate _ (mem_union_left _ (x.in_core c hi)) e
      exact (y.body _ b).2.2.1.trans_le (a.height _ c _ hi mem)
    · exact y.ports _ b _ c _ hi hv
  · intro B hb i hi j hj c
    rcases mem_union.mp hb with b|b
    · exact x.boundary _ b _ hi _ hj c
    · have hv := a.touches _ (y.in_core b hi) j (mem_union_right _ hj) c
      exact (disjoint_left.mp x.sep (a.parent hv) hj).elim

end Faces
