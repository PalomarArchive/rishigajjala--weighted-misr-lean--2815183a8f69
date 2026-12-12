module

public import Faces.NoNew

@[expose] public section

/-! The one-block splitting lemma, including both frame persistence and
separation of opposite cavities at grid vertices. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


/-- All cavities of I persist in K without any new neighbor. -/
structure Keeps (D : Plane) (I K : IDs) : Prop where
  sub : I ⊆ K
  old : ∀ E, Cavity D I E → Cavity D K E
  frame : ∀ E, Cavity D I E → ∀ i ∈ K, Borders D i E → i ∈ I

theorem Keeps.refl (D : Plane) (I : IDs) : Keeps D I I :=
  ⟨Subset.rfl,fun _ h => h,fun _ _ _ h _ => h⟩

theorem Keeps.trans (k : Keeps D I J) (l : Keeps D J K) : Keeps D I K :=
  ⟨k.sub.trans l.sub,fun E h => l.old E (k.old E h),fun E h i hi b =>
    k.frame E h i (l.frame E (k.old E h) _ hi b) b⟩

structure Pieces (D : Plane) (I J K : IDs) : Prop where
  left : Keeps D I K
  right : Keeps D J K
  all : ∀ E, Cavity D K E → Cavity D I E ∨ Cavity D J E
  sep : ∀ E G, Cavity D I E → Cavity D J G → ∀ p ∈ E, ∀ q ∈ G, ¬ Near p q

theorem Cavity.persist (hE : Cavity D I E) (hj : I ⊆ J)
    (h : ∀ x ∈ E, Free D J x) : Cavity D J E := by
  obtain ⟨p,hp⟩ := hE.nonempty
  refine ⟨hE.1,p,h _ hp,Set.ext fun q => ⟨fun hq => ?_,fun k =>
    (hE.mem_iff hp q).2 (Reach.mono k hj)⟩⟩
  have step (x y : Cell) (fy : Free D I y) (s : Step x y)
      (hx : x ∈ E ∧ Reach D J p x) : y ∈ E ∧ Reach D J p y :=
    let hy := hE.step hx.1 s fy
    ⟨hy,hx.2.trans (step_reach (h _ hx.1) (h _ hy) s)⟩
  exact (((hE.mem_iff hp _).1 hq) (fun x => x ∈ E ∧ Reach D J p x)
    (fun x y a b s => ⟨step x y b s,step y x a s.symm⟩) |>.mp ⟨hp,Reach.refl _ _ _⟩).2

theorem Split.no_pinch (h : Split D I J) (hel : ∀ i ∈ I, Eligible D i)
    (hj : j ∈ J) (hn : j ∉ I) (vp : InBlock D j p)
    (fp : Free D I p) (fq : Free D I q) (e : Near p q) : Reach D I p q := by
  by_contra bad
  obtain ⟨i,hi,k,hk,ne,ti,tk,_⟩ := pinch_two hel fp fq e bad
  have both (x) (hx : x ∈ I) (t : TouchCell D x p) : x ∈ J := by
    by_contra m
    exact h.apart _ hx m _ hj hn (contact_symm (contact_touch vp t))
  exact ne (h.one _ hi (both _ hi ti) _ hk (both _ hk tk))

theorem Split.outside (h : Split D I J) (hel : ∀ i ∈ I, Eligible D i)
    (hp : Packed D (I ∪ J)) (he : Exposed D (I ∪ J))
    (hj : j ∈ J) (hn : j ∉ I) (vp : InBlock D j p) : p ∈ Exterior D I := by
  have hj' := mem_union_right I hj
  obtain ⟨x,hx,y,hy,hnr⟩ := he _ hj'
  have f (z : Cell) (hz : InBlock D j z) : Free D I z :=
    free_of_packed hp hj' subset_union_left hn hz
  have ex := exterior_mono hx subset_union_left
  have r := h.no_pinch hel hj hn hy (f _ hy) (exterior_free ex) hnr
  exact (Reach.trans ex r.symm).trans (block_reach hy vp f)

theorem Split.keeps (h : Split D I J) (hel : ∀ i ∈ I, Eligible D i)
    (hp : Packed D (I ∪ J)) (he : Exposed D (I ∪ J)) : Keeps D I (I ∪ J) := by
  have frame (E) (hE : Cavity D I E) (j) (hj : j ∈ I ∪ J) (b : Borders D j E) : j ∈ I := by
    by_contra hn
    have mem := (mem_union.mp hj).resolve_left hn
    obtain ⟨q,hq,p,vp,hnr⟩ := b
    have ex := h.outside hel hp he mem hn vp
    have r := h.no_pinch hel mem hn vp (exterior_free ex) (hE.free hq) hnr
    exact hE.not_exterior hq (Reach.trans ex r)
  refine ⟨subset_union_left,fun E hE => hE.persist subset_union_left ?_,frame⟩
  intro p vp j hj hv
  exact hE.free vp _ (frame E hE j hj ⟨p,vp,p,hv,Near.refl _⟩) hv

theorem Split.pieces (h : Split D I J) (hel : ∀ i ∈ I ∪ J, Eligible D i)
    (hp : Packed D (I ∪ J)) (he : Exposed D (I ∪ J)) : Pieces D I J (I ∪ J) := by
  have ei (i) (hi : i ∈ I) := hel i (mem_union_left _ hi)
  have ej (j) (hj : j ∈ J) := hel j (mem_union_right _ hj)
  have k := h.keeps ei hp he
  have l := h.symm.keeps ej (by rw [union_comm]; exact hp) (by rw [union_comm]; exact he)
  rw [union_comm J I] at l
  refine ⟨k,l,?_,?_⟩
  · intro E hE
    obtain ⟨p,hx⟩ := hE.nonempty
    have f := free_union.mp (hE.free hx)
    rcases h.old ei hE hx with x|y
    · obtain ⟨G,hG,hg⟩ := cavity_exists f.1 x
      exact Or.inl ((hE.eq (k.old _ hG) hx hg).symm ▸ hG)
    · obtain ⟨G,hG,hg⟩ := cavity_exists f.2 y
      exact Or.inr ((hE.eq (l.old _ hG) hx hg).symm ▸ hG)
  · intro E G e g p vp q vq hn
    have ce := k.old _ e
    have cg := l.old _ g
    by_cases same : E = G
    · subst G
      obtain ⟨i,hi,j,hj,ne,bi,bj⟩ := ce.frame_two
      exact ne (h.one i (k.frame _ e _ hi bi) (l.frame _ g _ hi bi)
        j (k.frame _ e _ hj bj) (l.frame _ g _ hj bj))
    · have nr : ¬Reach D (I ∪ J) p q :=
        fun r => same (ce.eq cg ((ce.mem_iff vp q).2 r) vq)
      obtain ⟨i,hi,j,hj,ne,ip,jp,iq,jq⟩ := pinch_two hel (ce.free vp) (cg.free vq) hn nr
      exact ne (h.one i (k.frame _ e _ hi ⟨p,vp,ip⟩) (l.frame _ g _ hi ⟨q,vq,iq⟩)
        j (k.frame _ e _ hj ⟨p,vp,jp⟩) (l.frame _ g _ hj ⟨q,vq,jq⟩))

theorem split_pieces (h : Split D I J) (eq : I ∪ J = K)
    (hel : ∀ i ∈ K, Eligible D i) (hp : Packed D K) (he : Exposed D K) :
    Pieces D I J K := by
  subst K
  exact h.pieces hel hp he

end Faces
