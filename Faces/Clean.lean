module

public import Faces.Attachments

@[expose] public section

/-! Outside the exceptional list a component attaches at one marked
block and all its relevant contacts lie on one side of that block. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {M Z : IDs} {s t : Side} {U : Finset IDs} {d : Direction} {z : ℤ}

theorem touch_class (he : Eligible D i) (h : TouchCell D i p) (n : ¬InBlock D i p) :
    (∃ v, Corner D i v ∧ Incident p v) ∨ ∃ d, AtSide D i d p := by
  have ax := (touch_iff he _).1 h false
  have ay := (touch_iff he _).1 h true
  simp only [axis_false,axis_true] at ax ay
  rw [block_iff] at n
  by_cases x : left D i false ≤ p.1 ∧ p.1 < right D i false
  · right
    rcases (show p.2 = left D i true - 1 ∨ p.2 = right D i true by omega) with l|r
    · exact ⟨(true,true),l,x⟩
    · exact ⟨(true,false),r,x⟩
  by_cases y : left D i true ≤ p.2 ∧ p.2 < right D i true
  · right
    rcases (show p.1 = left D i false - 1 ∨ p.1 = right D i false by omega) with l|r
    · exact ⟨(false,true),l,y⟩
    · exact ⟨(false,false),r,y⟩
  left
  have get (a b u : ℤ) (h1 : a - 1 ≤ u ∧ u ≤ b) (h2 : ¬(a ≤ u ∧ u < b)) :
      ∃ v, (v = a ∨ v = b) ∧ u ≤ v ∧ v ≤ u+1 := by
    by_cases k : u < a
    · exact ⟨a,Or.inl rfl,by omega⟩
    · exact ⟨b,Or.inr rfl,by omega⟩
  obtain ⟨x0,a,b⟩ := get _ _ _ ax x
  obtain ⟨y0,c,e⟩ := get _ _ _ ay y
  exact ⟨(x0,y0),cases_axis false _ a c,cases_axis false _ b e⟩

theorem AtSide.eq (h : AtSide D i d p) : p = outside D (i,d) (axis p (!d.1)) := by
  rw [outside]
  exact same_of_axes d.1 (by rw [axis_pair]; exact h.1) (by rw [axis_pair_other])

theorem AtSide.visit (h : AtSide D i d p) (hj : j ∈ I) (v : InBlock D j p) :
    Visits D I (i,d) := ⟨axis p (!d.1),h.2.1,h.2.2,j,hj,h.eq ▸ v⟩

theorem outside_not_in (D : Plane) (s : Side) (z : ℤ) : ¬InBlock D s.1 (outside D s z) := by
  intro h
  have e := h s.2.1
  rw [outside,axis_pair,outerCoord] at e
  split_ifs at e <;> omega

theorem outside_as_axis (D : Plane) (s : Side) (z : ℤ) :
    outside D s z = pair (!s.2.1) z (outerCoord D s) := by
  unfold outside
  cases s.2.1 <;> rfl

theorem outside_corner (D : Plane) (s : Side) :
    outside D s (left D s.1 (!s.2.1)) ∈ cornerZone D s.1 := by
  apply in_zone (v := sidePoint D s (left D s.1 (!s.2.1)))
  · apply cases_axis s.2.1
    · rw [sidePoint,axis_pair,sideLine]
      split_ifs <;> simp
    · rw [sidePoint,axis_pair_other]
      exact Or.inl rfl
  · apply cases_axis s.2.1
    · rw [outside,sidePoint,axis_pair,axis_pair,outerCoord,sideLine]
      split_ifs <;> omega
    · rw [outside,sidePoint,axis_pair_other,axis_pair_other]
      omega

theorem untouched_side (h : AtSide D i d p) (n : ¬Visits D I (i,d))
    (e : Cavity D (I ∪ {i}) E) (hp : p ∈ E) : ∃ q ∈ cornerZone D i, q ∈ E := by
  let lo := left D i (!d.1)
  let hi := right D i (!d.1)
  let s : Side := (i,d)
  have free (u : ℤ) (l : lo ≤ u) (k : u < hi) : Free D (I ∪ {i}) (outside D s u) := by
    intro j hj hv
    rcases mem_union.mp hj with m|m
    · exact n ⟨u,l,k,j,m,hv⟩
    · rw [mem_singleton] at m
      subst j
      exact outside_not_in D s u hv
  refine ⟨outside D s lo,outside_corner D s, (e.mem_iff hp _).2 ?_⟩
  let z := axis p (!d.1)
  have h1 : lo ≤ z := h.2.1
  have h2 : z < hi := h.2.2
  have eq : p = outside D s z := h.eq
  rw [eq,outside_as_axis,outside_as_axis]
  apply step_segment
  intro u hu lt
  rw [← outside_as_axis]
  exact free u (by omega) (by omega)

/-- An admissible group can be detached from all the marks at this one
side. In particular, all contacts with its incoming label in fillings
will also be on the same side. -/
structure Works (D : Plane) (M I : IDs) (s : Side) : Prop where
  marked : s.1 ∈ M
  only : ∀ i ∈ I, ∀ j ∈ M, Contact D i j → j = s.1
  safe : Safe D I (some s)

def Good (D : Plane) (M I : IDs) : Prop := ∃ s, Works D M I s

theorem Works.extend (h : Works D M I s) (sub : M ⊆ Z) (avoid : Avoid D I (Z \ M)) :
    Works D Z I s := by
  refine ⟨sub h.marked,?_,h.safe⟩
  intro i hi j hj c
  by_cases m : j ∈ M
  · exact h.only _ hi _ m c
  · exact (avoid _ hi _ (mem_sdiff.mpr ⟨hj,m⟩) c).elim

theorem Islands.good (σ : Islands D Z M U) (hi : I ∈ U)
    (ht : ∃ i ∈ I, ∃ j ∈ M, Contact D i j) (no : I ∉ exceptions D M U) :
    Good D M I := by
  have clear : ClearCorners D M I := by
    intro i m v c vc
    exact no (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨i,m,mem_biUnion.mpr ⟨v,(corner_mem ..).2 c,mem_filter.mpr ⟨hi,vc⟩⟩⟩)))
  have zone (i : ℕ) (m : i ∈ M) (E) (e : Cavity D (I ∪ {i}) E) (p) (v : p ∈ E)
      (k : p ∈ cornerZone D i) : False :=
    no (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,m,mem_biUnion.mpr ⟨p,k,mem_filter.mpr ⟨hi,E,e,v⟩⟩⟩)))
  have classify {i j : ℕ} {p : Cell} (vi : i ∈ I) (b : InBlock D i p)
      (m : j ∈ M) (h : TouchCell D j p) : ∃ d, AtSide D j d p := by
    have miss : ¬InBlock D j p := fun x => disjoint_left.mp (σ.sep _ hi) m
      ((packed_unique σ.scene.packed (σ.sub _ hi vi) (σ.marked m) b x) ▸ vi)
    rcases touch_class (σ.scene.eligible _ (σ.marked m)) h miss with ⟨v,c,hv⟩|r
    · exact (clear _ m _ c ⟨i,vi,hv.vertex b⟩).elim
    · exact r
  have visit (i) (vi : i ∈ I) (j) (m : j ∈ M) (h : Contact D i j) :
      ∃ d, Visits D I (j,d) := by
    obtain ⟨p,b,hp⟩ := touch_of_contact (σ.scene.eligible _ (σ.sub _ hi vi))
      (σ.scene.eligible _ (σ.marked m)) h
    obtain ⟨d,k⟩ := classify vi b m hp
    exact ⟨d,k.visit vi b⟩
  obtain ⟨x,vx,a,va,ha⟩ := ht
  obtain ⟨d,vd⟩ := visit _ vx _ va ha
  have uniq (j : ℕ) (m : j ∈ M) (c : Direction) (vc : Visits D I (j,c)) : (j,c) = (a,d) := by
    by_contra ne
    have s1 : (j,c) ∈ allSides M := mem_product.mpr ⟨m,mem_univ _⟩
    have s2 : (a,d) ∈ allSides M := mem_product.mpr ⟨va,mem_univ _⟩
    exact no (mem_union_right _ (mem_biUnion.mpr ⟨_,s1,mem_biUnion.mpr
      ⟨_,s2,mem_filter.mpr ⟨hi,ne,clear,vc,vd⟩⟩⟩))
  refine ⟨(a,d),va,?_,?_⟩
  · intro i vi j m h
    obtain ⟨c,k⟩ := visit _ vi _ m h
    exact congrArg Prod.fst (uniq _ m c k)
  · intro b c eq
    injection eq with eq
    have he := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨disjoint_left.mp (σ.sep _ hi) va,?_⟩
    rintro p tp (⟨i,m,v⟩|⟨E,e,ep⟩)
    · obtain ⟨c,hc⟩ := classify m v va tp
      have hz : c = d := congrArg Prod.snd (uniq _ va c (hc.visit m v))
      exact hz ▸ hc
    · rcases touch_class (σ.scene.eligible _ (σ.marked va)) tp
        (e.free ep _ (mem_union_right _ (mem_singleton_self _))) with ⟨v,hv,cp⟩|⟨c,hc⟩
      · exact (zone _ va _ e _ ep (in_zone hv cp)).elim
      by_cases b : Visits D I (a,c)
      · have hz : c = d := congrArg Prod.snd (uniq _ va c b)
        exact hz ▸ hc
      obtain ⟨q,m,n⟩ := untouched_side hc b e ep
      exact (zone _ va E e q n m).elim

end Faces
