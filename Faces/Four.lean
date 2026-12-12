module

public import Faces.Circuit

@[expose] public section

/-! Four disjoint components touching the same two marked sides in
order would give a current with two incompatible values on the first
side. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {M Z : IDs} {s t : Side} {x y z w : ℤ}

theorem point_as_axis (D : Plane) (s : Side) (z : ℤ) :
    sidePoint D s z = pair (!s.2.1) z (sideLine D s) := by
  unfold sidePoint
  cases s.2.1 <;> rfl

theorem Setting.no_detour (σ : Setting D M K s t)
    (h1 : Land D I s x) (h3 : Land D J s y) (hz : x < z) (hy : z < y) (hw : y < w)
    (vz : OnWall D s (sidePoint D s z) (!s.2.1))
    (vw : OnWall D s (sidePoint D s w) (!s.2.1))
    (ez : outside D s z ∈ Exterior D (M ∪ K)) (ew : outside D s w ∈ Exterior D (M ∪ K))
    (route : Path (fun v a => Within D K v a ∨ OnWall D t v a)
      (sidePoint D s x) (sidePoint D s y)) : False := by
  obtain ⟨g,hg,dg⟩ := route
  let l := lineFlow (!s.2.1) (sideLine D s) x y
  let f : Current := fun v a => l v a - g v a
  have hl (v a) (hn : l v a ≠ 0) : OnWall D s v a := by
    obtain ⟨eq,m,b,c⟩ := line_supported _ _ _ _ _ _ hn
    rw [Bool.not_not] at m
    exact ⟨eq,m,h1.1.trans b,c.trans h3.2.1⟩
  have hf : Supported (Track D K s t) f := by
    intro v a hn
    by_cases h : g v a = 0
    · exact Or.inr (Or.inl (hl v a fun e => hn (by simp [f,h,e])))
    · exact (hg v a h).imp id Or.inr
  have closed (v) : div f v = 0 := by
    have h := lineFlow_div (!s.2.1) (sideLine D s) x y (hz.trans hy).le v
    have k := dg v
    rw [point_as_axis,point_as_axis] at k
    change div l v = _ at h
    simp only [f,div] at h k ⊢
    omega
  obtain ⟨P,hd⟩ := current_dual f closed
  obtain ⟨p,hp⟩ := block_exists (σ.scene.eligible _ (mem_union_left _ σ.first))
  have event (n : ℤ) (hs : OnWall D s (sidePoint D s n) (!s.2.1))
      (he : outside D s n ∈ Exterior D (M ∪ K)) :
      l (sidePoint D s n) (!s.2.1) = 0 ↔ P home = P p := by
    have e : sidePoint D s n ∈ Exterior D (M ∪ K) ∨
        down (sidePoint D s n) (!(!s.2.1)) ∈ Exterior D (M ∪ K) :=
      by
        rcases outside_cases D s n with r|r
        · exact Or.inl (r ▸ he)
        · exact Or.inr (r ▸ he)
    have g0 : g (sidePoint D s n) (!s.2.1) = 0 :=
      by_contra fun b => σ.unvisited hs (e.imp exterior_free exterior_free) (hg _ _ b)
    have eq := σ.potential_wall hf hd hp hs e
    simpa only [f,g0,sub_zero] using eq
  have h0 : l (sidePoint D s w) (!s.2.1) = 0 := by
    apply ite_eq_right
    intro e
    have lt := e.2.2.2
    rw [sidePoint,axis_pair_other] at lt
    exact (not_lt.mpr hw.le) lt
  have h1 : l (sidePoint D s z) (!s.2.1) = 1 := by
    apply ite_eq_left
    simp only [Segment,Bool.not_not,sidePoint,axis_pair,axis_pair_other]
    exact ⟨trivial,trivial,hz.le,hy⟩
  have h2 := (event z vz ez).2 ((event w vw ew).1 h0)
  exact one_ne_zero (h1.symm.trans h2)

/-- A collection of pairwise non-touching connected sets among the
unmarked exposed rectangles. They need not exhaust the family. -/
structure Islands (D : Plane) (Z M : IDs) (U : Finset IDs) : Prop where
  scene : Scene D Z
  marked : M ⊆ Z
  sub : ∀ I ∈ U, I ⊆ Z
  sep : ∀ I ∈ U, Disjoint M I
  nonempty : ∀ I ∈ U, I.Nonempty
  conn : ∀ I ∈ U, Net.Connected (Contact D) I
  apart : ∀ I ∈ U, ∀ J ∈ U, I ≠ J → Avoid D I J

variable {U : Finset IDs}

theorem Avoid.disjoint (ha : Avoid D I J) (h : ∀ i ∈ I, Eligible D i) : Disjoint I J :=
  disjoint_left.mpr fun i hi hj =>
    ha i hi i hj fun a => ⟨(size_pos (h _ hi) a).le,(size_pos (h _ hi) a).le⟩

theorem Islands.disjoint (σ : Islands D Z M U) (hi : I ∈ U) (hj : J ∈ U) (ne : I ≠ J) :
    Disjoint I J := (σ.apart _ hi _ hj ne).disjoint (σ.scene.mono (σ.sub I hi)).eligible

theorem Islands.out (σ : Islands D Z M U) (hi : I ∈ U) (hj : J ∈ U) (hk : K ∈ U)
    (m : K ≠ I) (n : K ≠ J) (clear : ClearCorners D M K) (h : Land D K s z) :
    outside D s z ∈ Exterior D (M ∪ (I ∪ J)) := by
  obtain ⟨i,vi,b⟩ := h.2.2
  apply σ.scene.exterior (union_subset σ.marked (union_subset (σ.sub _ hi) (σ.sub _ hj)))
    (σ.sub _ hk) _ _ vi b
  · exact disjoint_union_right.mpr ⟨(σ.sep _ hk).symm,
      disjoint_union_right.mpr ⟨σ.disjoint hk hi m,σ.disjoint hk hj n⟩⟩
  · intro i v p c
    rcases mem_union.mp v with vi|vi
    · exact clear _ vi _ c
    rcases mem_union.mp vi with a|a
    · exact (σ.apart _ hi _ hk m.symm).clearCorners (σ.scene.mono (σ.sub _ hi)).eligible _ a _ c
    · exact (σ.apart _ hj _ hk n.symm).clearCorners (σ.scene.mono (σ.sub _ hj)).eligible _ a _ c

theorem Islands.no_four (σ : Islands D Z M U) (hs : s.1 ∈ M) (ht : t.1 ∈ M) (diff : s ≠ t)
    {A B C H : IDs} (ha : A ∈ U) (hb : B ∈ U) (hc : C ∈ U) (hh : H ∈ U)
    (a : Land D A s x) (b : Land D B s z) (c : Land D C s y) (h : Land D H s w)
    (cb : ClearCorners D M B) (ch : ClearCorners D M H)
    (va : Visits D A t) (vc : Visits D C t)
    (l1 : x < z) (l2 : z < y) (l3 : y < w)
    (ne1 : B ≠ A) (ne2 : B ≠ C) (ne3 : H ≠ A) (ne4 : H ≠ C) : False := by
  let K := A ∪ C
  have set : Setting D M K s t :=
    ⟨σ.scene.mono (union_subset σ.marked (union_subset (σ.sub _ ha) (σ.sub _ hc))),
      disjoint_union_right.mpr ⟨σ.sep _ ha,σ.sep _ hc⟩,hs,ht,diff⟩
  apply set.no_detour a c l1 l2 l3 b.wall h.wall (σ.out ha hc hb ne1 ne2 cb b)
    (σ.out ha hc hh ne3 ne4 ch h)
  obtain ⟨u,vu⟩ := va
  obtain ⟨v,vv⟩ := vc
  have r := component_path (σ.scene.mono (σ.sub _ ha)).eligible (σ.conn _ ha) a.vertex vu.vertex
  have f := component_path (σ.scene.mono (σ.sub _ hc)).eligible (σ.conn _ hc) vv.vertex c.vertex
  refine Path.trans (r.mono ?_) (Path.trans ((wall_path vu vv).mono ?_) (f.mono ?_))
  · rintro p k ⟨i,hi,m⟩
    exact Or.inl ⟨i,mem_union_left _ hi,m⟩
  · exact fun _ _ => Or.inr
  · rintro p k ⟨i,hi,m⟩
    exact Or.inl ⟨i,mem_union_right _ hi,m⟩

end Faces
