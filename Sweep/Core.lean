module

public import Sweep.Model

@[expose] public section

/-!
# Geometry and finite sets for the rectangular sweep

Intervals are open and may share endpoints. Obstacles and protected
rectangles are disjoint only as open sets. The only subtractions of measure
implicit in this file are the omitted grid lines in a tiling.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {I J K : Span} {P Q R T : Box} {gx gy L : Finset ℝ}
  {S F A : Finset Box} {x y : ℝ}

lemma span_eq (l : I.lo = J.lo) (h : I.hi = J.hi) : I = J := by
  rcases I with ⟨_,_,_⟩
  rcases J with ⟨_,_,_⟩
  dsimp at l h
  subst_vars
  rfl

lemma box_eq (x : P.X = Q.X) (y : P.Y = Q.Y) : P = Q := by
  calc
    P = ⟨P.X,P.Y⟩ := rfl
    _ = ⟨Q.X,Q.Y⟩ := by rw [x,y]
    _ = Q := rfl

lemma span_antisymm (le : I.within J) (ge : J.within I) : I = J :=
  span_eq (le_antisymm ge.1 le.1) (le_antisymm le.2 ge.2)

lemma over_symm (h : Overlap I J) : Overlap J I := by
  obtain ⟨x,u,v⟩ := h
  exact ⟨x,v,u⟩

lemma over_sub (h : Overlap I J) (e : J.within K) : Overlap I K := by
  obtain ⟨x,u,v⟩ := h
  exact ⟨x,u,shup e v⟩

lemma over_lo (h : I.lo = J.lo) : Overlap I J :=
  overlap_of_bounds (h.trans_lt J.proper) (h.symm.trans_lt I.proper)

lemma over_hi (h : I.hi = J.hi) : Overlap I J :=
  overlap_of_bounds (I.proper.trans_eq h) (J.proper.trans_eq h.symm)

lemma overlap_iff : Overlap I J ↔ I.lo < J.hi ∧ J.lo < I.hi := by
  constructor
  · rintro ⟨z,⟨a,b⟩,c,d⟩
    exact ⟨a.trans d,c.trans b⟩
  · exact fun h => overlap_of_bounds h.1 h.2

lemma meet_symm (h : P.meets Q) : Q.meets P := by
  obtain ⟨x,y,u,v⟩ := h
  exact ⟨x,y,v,u⟩

lemma meet_of_fit (h : P.within Q) : P.meets Q :=
  meetUp (brefl _) h (meetSelf _)

lemma span_from (h : Overlap I J) (no : ¬ I.hit J.lo) (no' : ¬ I.hit J.hi) :
    I.within J := by
  obtain ⟨a,b⟩ := overlap_iff.mp h
  exact ⟨(no_hit_side no).resolve_left b.not_ge, (no_hit_side no').resolve_right a.not_ge⟩

lemma span_unstabbed (h : Overlap I J) (no : ¬ Stab L I) (e : Ends L J) :
    I.within J :=
  span_from h (fun cut => no ⟨_,e.1,cut⟩) (fun cut => no ⟨_,e.2,cut⟩)

lemma endpoint_of_partial (h : Overlap I J) (part : ¬ I.within J) :
    I.hit J.lo ∨ I.hit J.hi := by
  by_cases lo : I.hit J.lo
  · exact .inl lo
  · exact .inr (Classical.byContradiction fun hi => part (span_from h lo hi))

lemma span_sub_grid (s : L ⊆ gy) (e : Ends L I) : Ends gy I := ⟨s e.1,s e.2⟩

/-- A grid interval or rectangle can be selected from finite coordinates. -/
def spans (G : Finset ℝ) : Finset Span :=
  G.biUnion fun a => G.biUnion fun b => if h : a < b then {⟨a,b,h⟩} else ∅

lemma mem_spans : I ∈ spans L ↔ Ends L I := by
  constructor
  · intro h
    obtain ⟨a,ha,n⟩ := mem_biUnion.mp h
    obtain ⟨b,hb,m⟩ := mem_biUnion.mp n
    split at m
    · obtain rfl := mem_singleton.mp m
      exact ⟨ha,hb⟩
    · exact (notMem_empty _ m).elim
  · rintro ⟨l,r⟩
    exact mem_biUnion.mpr ⟨_,l,mem_biUnion.mpr ⟨_,r,by rw [dite_eq_left I.proper]; exact mem_singleton_self I⟩⟩

def boxes (gx gy : Finset ℝ) : Finset Box :=
  ((spans gx) ×ˢ (spans gy)).image fun p => ⟨p.1,p.2⟩

lemma mem_boxes : P ∈ boxes gx gy ↔ OnGrid gx gy P := by
  constructor
  · intro h
    obtain ⟨⟨X,Y⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨x,y⟩ := mem_product.mp hp
    exact ⟨mem_spans.mp x,mem_spans.mp y⟩
  · exact fun h => mem_image.mpr ⟨(P.X,P.Y),
      mem_product.mpr ⟨mem_spans.mpr h.1,mem_spans.mpr h.2⟩,rfl⟩

def Free (S : Finset Box) (R : Box) := ∀ T ∈ S, ¬ R.meets T

lemma free_small (sub : R.within P) (h : Free S P) : Free S R :=
  fun _ ht m => h _ ht (meetUp sub (brefl _) m)

/-- A board with an already placed collection of rectangles. -/
structure Board (gx gy : Finset ℝ) (Q : Box) (S : Finset Box) : Prop where
  sides : OnGrid gx gy Q
  grid : ∀ R ∈ S, OnGrid gx gy R
  pieces : Pieces Q S

/-- The outstanding protected rectangles are compatible with all the
obstacles, and with one another. -/
structure OpenTask (gx gy : Finset ℝ) (Q : Box) (S A : Finset Box) : Prop where
  board : Board gx gy Q S
  grid : ∀ R ∈ A, OnGrid gx gy R
  pieces : Pieces Q A
  free : ∀ R ∈ A, Free S R

lemma task_start (hq : OnGrid gx gy Q) (g : ∀ R ∈ S ∪ A, OnGrid gx gy R)
    (p : Pieces Q (S ∪ A)) (d : Disjoint S A) : OpenTask gx gy Q S A := by
  refine ⟨⟨hq,fun _ h => g _ (mem_union_left _ h),
    ⟨fun _ h => p.sub _ (mem_union_left _ h),
     fun _ h _ m => p.apart _ (mem_union_left _ h) _ (mem_union_left _ m)⟩⟩,
    fun _ h => g _ (mem_union_right _ h),
    ⟨fun _ h => p.sub _ (mem_union_right _ h),
     fun _ h _ m => p.apart _ (mem_union_right _ h) _ (mem_union_right _ m)⟩,?_⟩
  intro R hr T ht hit
  have e := p.apart R (mem_union_right _ hr) T (mem_union_left _ ht) hit
  exact disjoint_left.mp d ht (e ▸ hr)

lemma union_pieces (a : Pieces Q S) (b : Pieces Q A) (f : ∀ R ∈ A, Free S R) :
    Pieces Q (S ∪ A) := by
  constructor
  · intro R h
    exact (mem_union.mp h).elim (a.sub R) (b.sub R)
  · intro R hr T ht meet
    rcases mem_union.mp hr with h|h <;> rcases mem_union.mp ht with k|k
    · exact a.apart R h T k meet
    · exact (f _ k _ h (meet_symm meet)).elim
    · exact (f _ h _ k meet).elim
    · exact b.apart R h T k meet

lemma Board.add (b : Board gx gy Q S) (p : Pieces Q A)
    (g : ∀ R ∈ A, OnGrid gx gy R) (f : ∀ R ∈ A, Free S R) :
    Board gx gy Q (S ∪ A) :=
  ⟨b.sides,fun R h => (mem_union.mp h).elim (b.grid R) (g R),union_pieces b.pieces p f⟩

end Sweep
