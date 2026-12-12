module

public import Guillotine.Interface

@[expose] public section

/-!
# Horizontal spans of the overlap stars

A span contains each projection it meets and has no uncovered
interior point. Consequently two such spans agree whenever they
meet. Assigning one separating height to each distinct span will
cost at most one height per endpoint of any child.
-/
noncomputable section
namespace Guillotine.Line
open Finset
open scoped Classical

variable {B P : Finset Rect} {I J K W : Iv} {a b p u : Rect} {z : ℝ}

def Between (I J : Iv) (z : ℝ) : Prop :=
  (I.r ≤ z ∧ z ≤ J.l) ∨ (J.r ≤ z ∧ z ≤ I.l)

lemma Between.left (h : Between I J z) : ¬I.Hit z :=
  fun e => h.elim (fun s => e.2.not_ge s.1) (fun s => e.1.not_ge s.2)

lemma Between.right (h : Between I J z) : ¬J.Hit z :=
  fun e => h.elim (fun s => e.1.not_ge s.2) (fun s => e.2.not_ge s.1)

lemma Between.hit (h : Between I J z) (first : I.Inside W)
    (second : K.Inside J) (third : K.Inside W) : W.Hit z := by
  rcases h with e | e
  · exact ⟨first.1.trans_lt (I.pos.trans_le e.1),
      (e.2.trans second.1).trans_lt (K.pos.trans_le third.2)⟩
  exact ⟨third.1.trans_lt (K.pos.trans_le (second.2.trans e.1)),
    e.2.trans_lt (I.pos.trans_le first.2)⟩

lemma meet_of_left (h : I.Hit J.l) : I.Meets J := ⟨h.1.trans J.pos,h.2⟩
lemma meet_of_right (h : I.Hit J.r) : I.Meets J := ⟨h.1,J.pos.trans h.2⟩

lemma common_point (h : I.Meets J) : ∃ z, I.Hit z ∧ J.Hit z := by
  obtain ⟨x,xl,xr⟩ := exists_between
    (max_lt (lt_min I.pos h.1) (lt_min h.2 J.pos))
  exact ⟨x,⟨(max_lt_iff.mp xl).1,(lt_min_iff.mp xr).1⟩,
    (max_lt_iff.mp xl).2,(lt_min_iff.mp xr).2⟩

structure Span (B P : Finset Rect) (I : Iv) : Prop where
  cover : ∀ z, I.Hit z → ∃ q ∈ B ∪ P, q.x.Hit z
  closed : ∀ q ∈ B ∪ P, q.x.Meets I → q.x.Inside I
  complete : ∀ b ∈ B, ∀ p ∈ P, b.x.Meets I → p.x.Meets I → b.x.Meets p.x

lemma Span.left (h : Span B P I) (ha : a ∈ B ∪ P) : ¬a.x.Hit I.l :=
  fun e => e.1.not_ge (h.closed a ha (meet_of_left e)).1

lemma Span.right (h : Span B P I) (ha : a ∈ B ∪ P) : ¬a.x.Hit I.r :=
  fun e => e.2.not_ge (h.closed a ha (meet_of_right e)).2

lemma Span.into (h : Span B P I) (g : Span B P J) (e : I.Meets J) : I.Inside J := by
  apply Iv.inside_of_no_ends e
  · intro m
    obtain ⟨a,ha,x⟩ := h.cover _ m
    exact g.left ha x
  intro m
  obtain ⟨a,ha,x⟩ := h.cover _ m
  exact g.right ha x

lemma Span.eq (h : Span B P I) (g : Span B P J) (e : I.Meets J) : I = J := by
  have s := h.into g e
  have t := g.into h e.swap
  exact Iv.ext (le_antisymm t.1 s.1) (le_antisymm s.2 t.2)

/-- Project all members meeting the center. The two extreme members
and the center already cover the entire projection. -/
private lemma hub_hull (h : Hub B P u) :
    ∃ I, Solid Rect.x ((B ∪ P).filter fun v => u.x.Meets v.x) I := by
  let D := (B ∪ P).filter fun v => u.x.Meets v.x
  have du : u ∈ D := mem_filter.mpr ⟨h.mem,(Iv.Inside.refl _).meets⟩
  have ne : D.Nonempty := ⟨u,du⟩
  obtain ⟨l,hl,min⟩ := D.exists_min_image (fun v => v.x.l) ne
  obtain ⟨r,hr,max⟩ := D.exists_max_image (fun v => v.x.r) ne
  refine ⟨⟨l.x.l,r.x.r,l.x.pos.trans_le (max _ hl)⟩,
    fun v hv => ⟨min v hv,max v hv⟩,?_⟩
  intro z hz
  by_cases e : u.x.Hit z
  · exact ⟨u,du,e⟩
  rcases le_or_gt z u.x.l with q | q
  · exact ⟨l,hl,hz.1,q.trans_lt (mem_filter.mp hl).2.1⟩
  have k : u.x.r ≤ z := le_of_not_gt fun b => e ⟨q,b⟩
  exact ⟨r,hr,(mem_filter.mp hr).2.2.trans_le k,hz.2⟩

lemma span_exists (f : Flat B) (g : Flat P) (stars : AtMostOne B P ∨ AtMostOne P B)
    (ha : a ∈ B) : ∃ I : Iv, Span B P I ∧ a.x.Inside I := by
  obtain ⟨u,h,ua⟩ := hub_for f g stars ha
  obtain ⟨I,solid⟩ := hub_hull h
  have near : ∀ v ∈ B ∪ P, v.x.Meets I → u.x.Meets v.x := by
    intro v hv meet
    obtain ⟨x,hx,xi⟩ := common_point meet
    obtain ⟨w,hw,xw⟩ := solid.cover x xi
    obtain ⟨ws,uw⟩ := mem_filter.mp hw
    exact h.closed _ ws _ hv uw (xw.meets hx)
  refine ⟨I,⟨?_,?_,?_⟩,solid.within a (mem_filter.mpr ⟨mem_union_left _ ha,ua⟩)⟩
  · intro z hz
    obtain ⟨v,hv,hx⟩ := solid.cover z hz
    exact ⟨v,(mem_filter.mp hv).1,hx⟩
  · exact fun v hv meet => solid.within _ (mem_filter.mpr ⟨hv,near v hv meet⟩)
  exact fun b hb p hp m n => h.complete _ hb _ hp (near _ (mem_union_left _ hb) m)
    (near _ (mem_union_right _ hp) n)

end Guillotine.Line
