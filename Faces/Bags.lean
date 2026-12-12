module

public import Faces.Merge

@[expose] public section

/-! Forest construction by induction on the remaining ranking levels. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {X Y Z M : IDs} {u v : Option Side} {t h l : ℕ} {F H : Forest} {U : Finset IDs}
variable {rnk : ℕ → ℕ}

theorem Islands.keeps (σ : Islands D Z M U) (safe : ∀ I ∈ U, Good D M I) :
    Keeps D M (M ∪ U.biUnion id) := by
  induction U using Finset.induction_on with
  | empty => simpa using Keeps.refl D M
  | @insert Y U n ih =>
    have sub : U ⊆ insert Y U := subset_insert _ _
    have base := ih (σ.mono sub) (fun i hi => safe _ (sub hi))
    have hy := mem_insert_self Y U
    obtain ⟨s,g⟩ := safe Y hy
    have av := σ.rest hy sub n
    have dj := av.disjoint (σ.scene.mono (σ.sub _ hy)).eligible
    have att : Split D (M ∪ U.biUnion id) (Y ∪ {s.1}) := by
      apply Split.at_port (disjoint_union_left.mpr ⟨σ.sep _ hy,dj.symm⟩)
        (singleton_subset_iff.mpr (mem_union_left _ g.marked)) (by simp)
      intro i hi m j hj c
      rcases mem_union.mp hi with v|v
      · exact m (mem_singleton.mpr (g.only _ hj _ v (contact_symm c)))
      · exact av _ hj _ v (contact_symm c)
    have h1 : M ∪ U.biUnion id ∪ (Y ∪ {s.1}) = M ∪ (insert Y U).biUnion id := by
      rw [biUnion_insert,id]
      ext i
      have a : i = s.1 → i ∈ M := fun eq => eq.symm ▸ g.marked
      simp only [mem_union,mem_singleton]
      tauto
    have small := σ.scene.mono (Finset.union_subset σ.marked σ.union_subset)
    exact base.trans (split_pieces att h1 small.eligible small.packed small.exposed).left

theorem Safe.restrict (h : Safe D X u) (inc : Y ⊆ X)
    (k : Keeps D (Y ∪ port u) (X ∪ port u)) : Safe D Y u := by
  intro a d eq
  obtain ⟨n,v⟩ := h a d eq
  refine ⟨fun p => n (inc p),?_⟩
  intro p hp hr
  apply v p hp
  rcases hr with ⟨i,hi,z⟩|⟨E,e,x⟩
  · exact Or.inl ⟨i,inc hi,z⟩
  · exact Or.inr ⟨E,k.old _ e,x⟩

theorem group_islands (σ : Scene D (X ∪ port u)) (safe : Safe D X u) (inc : M ⊆ X) :
    Islands D (X ∪ port u) (M ∪ port u) (parts D (X \ M)) := by
  apply parts_islands σ (union_subset_union inc Subset.rfl) (sdiff_subset.trans subset_union_left)
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,n⟩ := mem_sdiff.mp hj
  exact (mem_union.mp hi).elim n (disjoint_left.mp safe.disjoint x)

theorem group_keeps (σ : Scene D (X ∪ port u)) (safe : Safe D X u) (inc : M ⊆ X)
    (stable : ∀ Y ∈ parts D (X \ M), Good D (M ∪ port u) Y) :
    Safe D M u := by
  have k := (group_islands σ safe inc).keeps stable
  have eq : M ∪ port u ∪ (parts D (X \ M)).biUnion id = X ∪ port u := by
    rw [parts_cover,union_right_comm,union_sdiff_of_subset inc]
  rw [eq] at k
  exact safe.restrict inc k

theorem rank_restrict (hr : Net.Ranking (Contact D) X rnk t) (sub : Y ⊆ X) :
    Net.Ranking (Contact D) Y rnk t :=
  ⟨fun _ hy => hr.1 _ (sub hy),fun C h => hr.2 C (h.trans sub)⟩

theorem solve_connected (σ : Scene D (X ∪ port u)) (safe : Safe D X u)
    (cn : Net.Connected (Contact D) X) (n : X.Nonempty)
    (hr : Net.Ranking (Contact D) X rnk t)
    (rank : ∀ i ∈ X, t ≤ rnk i + h) :
    ∃ F, Built D X u t h F := by
  induction h generalizing X u with
  | zero =>
    obtain ⟨i,hi⟩ := n
    have lo := rank _ hi
    have up := hr.1 _ hi
    omega
  | succ h ih =>
    have rr := root_spec hr Subset.rfl n cn
    let A : IDs := {root rnk X}
    have sub : A ⊆ X := singleton_subset_iff.mpr rr.1
    have bound : A.card + 1 ≤ bagBound 0 := by simp [A,bagBound]
    have start : Lower D X (port u) A rnk 0 := fun _ _ _ _ => Nat.zero_le _
    obtain ⟨M,has,inc,cap,done⟩ := stabilize σ safe.disjoint (port_card _) cn hr
      sub (singleton_nonempty _) bound start (n := t) (by omega)
    rw [zero_add] at cap
    have mark : root rnk X ∈ M := has (mem_singleton_self _)
    have mn : M.Nonempty := ⟨_,mark⟩
    have rootSafe := group_keeps σ safe inc done
    have base : Built D M u t (h+1) {⟨M,u,h⟩} :=
      Built.singleton M u mn rootSafe (by omega)
    have sg := group_islands σ safe inc
    suffices ready : ∀ Y ∈ parts D (X \ M), ∃ v l H,
        Built D Y v t l H ∧ l ≤ h+1 ∧ Attaches D M u {⟨M,u,h⟩} Y v l by
      obtain ⟨H,_,built⟩ := base.merge sg ready
      rw [parts_cover,union_sdiff_of_subset inc] at built
      exact ⟨H,built⟩
    intro Y hy
    have yx : Y ⊆ X := (part_sub hy).trans sdiff_subset
    obtain ⟨s,g⟩ := done _ hy
    obtain ⟨i,vi,j,vj,c⟩ := comp_touches cn inc mn hy
    have jm : s.1 ∈ M := (g.only _ vi _ (mem_union_left _ vj) c) ▸ vj
    have ps : port (some s) ⊆ M := singleton_subset_iff.mpr jm
    have ys := σ.mono (union_subset (yx.trans subset_union_left) ((ps.trans inc).trans subset_union_left))
    have ry : ∀ i ∈ Y, t ≤ rnk i + h := by
      intro i hi
      have n : i ≠ root rnk X :=
        fun eq => (mem_sdiff.mp (part_sub hy hi)).2 (eq.symm ▸ mark)
      have m := rr.2 _ (yx hi) n
      have r := rank _ rr.1
      omega
    obtain ⟨G,b⟩ := ih ys g.safe (part_conn hy) (part_ne hy) (rank_restrict hr yx) ry
    refine ⟨some s,h,G,b,Nat.le_succ _,sg.sep Y hy,ps,?_,?_⟩
    · exact fun i hi j hj e => mem_singleton.mpr (g.only _ hi _ hj e)
    · intro C hc j m e
      rw [mem_singleton] at hc
      subst C
      exact le_rfl

theorem bagTheorem : BagTheorem := by
  intro D I rnk t hel hp he hr
  have σ : Scene D I := ⟨hel,hp,he⟩
  have base := Built.from_empty D t t
  have islands : Islands D I (∅ ∪ port none) (parts D I) :=
    parts_islands σ (by simp [port]) Subset.rfl (by simp [port])
  suffices ready : ∀ Y ∈ parts D I, ∃ v l H,
      Built D Y v t l H ∧ l ≤ t ∧ Attaches D ∅ none ∅ Y v l by
    obtain ⟨H,_,built⟩ := base.merge islands ready
    rw [parts_cover,empty_union] at built
    exact ⟨H,built.valid⟩
  intro Y hy
  have ys : Scene D (Y ∪ port none) := by simpa [port] using σ.mono (part_sub hy)
  have safe : Safe D Y none := by simp [Safe]
  obtain ⟨G,h⟩ := solve_connected ys safe (part_conn hy) (part_ne hy)
    (rank_restrict hr (part_sub hy)) (h := t) (by intros; omega)
  refine ⟨none,t,G,h,le_rfl,?_⟩
  constructor <;> simp [port]

end Faces
