module

public import Sweep.Gaps

@[expose] public section

/-!
# Maximal runs between two persistent vertical guards

A clean rectangle is empty, both sides are supported by walls or by
obstacles throughout its height, and its height endpoints are selected
levels. A run is such a rectangle extended vertically as far as possible.
Overlapping runs coincide, including when several obstacles share a side
coordinate.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy L : Finset ℝ} {Q R T U : Box} {X Y Z I : Span} {S : Finset Box}

def hull (Y Z : Span) : Span :=
  ⟨min Y.lo Z.lo,max Y.hi Z.hi,
    lt_of_le_of_lt (min_le_left _ _) (Y.proper.trans_le (le_max_left _ _))⟩

lemma hullL (Y Z : Span) : Y.within (hull Y Z) :=
  ⟨min_le_left _ _,le_max_left _ _⟩

lemma hullR (Y Z : Span) : Z.within (hull Y Z) :=
  ⟨min_le_right _ _,le_max_right _ _⟩

lemma hull_le (a : Y.within I) (b : Z.within I) : (hull Y Z).within I :=
  ⟨le_min a.1 b.1,max_le a.2 b.2⟩

lemma hull_grid (a : Ends L Y) (b : Ends L Z) : Ends L (hull Y Z) := by
  constructor
  · change min Y.lo Z.lo ∈ L
    exact (min_choice Y.lo Z.lo).elim (fun e => e.symm ▸ a.1) (fun e => e.symm ▸ b.1)
  · change max Y.hi Z.hi ∈ L
    exact (max_choice Y.hi Z.hi).elim (fun e => e.symm ▸ a.2) (fun e => e.symm ▸ b.2)

lemma hull_overlap (h : Overlap Y Z) (m : Overlap (hull Y Z) I) :
    Overlap Y I ∨ Overlap Z I := by
  by_cases a : Overlap Y I
  · exact .inl a
  by_cases b : Overlap Z I
  · exact .inr b
  obtain ⟨yz,zy⟩ := overlap_iff.mp h
  obtain ⟨l,r⟩ := overlap_iff.mp m
  rcases before_or_after a with u|u <;> rcases before_or_after b with v|v
  · exact (r.not_ge (max_le u v)).elim
  · exfalso; linarith [I.proper]
  · exfalso; linarith [I.proper]
  · exact (l.not_ge (le_min u v)).elim

lemma guard_hull (p : Pieces Q S) (h : Overlap Y Z)
    (a : Guard Q S X (fun T => Y.within T.Y))
    (b : Guard Q S X (fun T => Z.within T.Y)) :
    Guard Q S X (fun T => (hull Y Z).within T.Y) := by
  have yy {R T : Box} (r : Y.within R.Y) (t : Z.within T.Y) : Overlap R.Y T.Y :=
    over_sub (over_symm (over_sub (over_symm h) r)) t
  constructor
  · rcases a.left with w|⟨R,hr,e,m⟩
    · exact .inl w
    rcases b.left with w|⟨T,ht,f,n⟩
    · exact .inl w
    have eq := p.apart R hr T ht (meet_of_overlap (over_hi (e.trans f.symm)) (yy m n))
    subst T
    exact .inr ⟨R,hr,e,hull_le m n⟩
  · rcases a.right with w|⟨R,hr,e,m⟩
    · exact .inl w
    rcases b.right with w|⟨T,ht,f,n⟩
    · exact .inl w
    have eq := p.apart R hr T ht (meet_of_overlap (over_lo (e.trans f.symm)) (yy m n))
    subst T
    exact .inr ⟨R,hr,e,hull_le m n⟩

structure Clean (Q : Box) (S : Finset Box) (L : Finset ℝ) (R : Box) : Prop where
  fit : R.within Q
  free : Free S R
  fence : Fence Q S R
  levels : Ends L R.Y

structure Run (Q : Box) (S : Finset Box) (L : Finset ℝ) (R : Box) : Prop
    extends Clean Q S L R where
  maximal : ∀ T, Clean Q S L T → T.X = R.X → R.Y.within T.Y → T = R

def runs (gx L : Finset ℝ) (Q : Box) (S : Finset Box) :=
  (boxes gx L).filter (Run Q S L)

lemma Clean.grid (h : Clean Q S L R) (b : Board gx gy Q S) :
    OnGrid gx L R := ⟨h.fence.grid b,h.levels⟩

lemma run_mem (b : Board gx gy Q S) : R ∈ runs gx L Q S ↔ Run Q S L R :=
  mem_filter.trans ⟨And.right,fun h => ⟨mem_boxes.mpr (h.toClean.grid b),h⟩⟩

lemma extend (b : Board gx gy Q S) (c : Clean Q S L R) :
    ∃ U ∈ runs gx L Q S, U.X = R.X ∧ R.Y.within U.Y := by
  let eligible (U : Box) := Clean Q S L U ∧ U.X = R.X ∧ R.Y.within U.Y
  let E := (boxes gx L).filter eligible
  have m : R ∈ E := mem_filter.mpr ⟨mem_boxes.mpr (c.grid b),c,rfl,srefl _⟩
  obtain ⟨U,hu,maximal⟩ := exists_max_image E (fun T => T.Y.hi - T.Y.lo) ⟨R,m⟩
  obtain ⟨_,cu,eq,le⟩ := mem_filter.mp hu
  refine ⟨U,(run_mem b).mpr ⟨cu,?_⟩,eq,le⟩
  intro T ct e w
  have ht : T ∈ E := mem_filter.mpr
    ⟨mem_boxes.mpr (ct.grid b),ct,e.trans eq,strans le w⟩
  have m := maximal T ht
  obtain ⟨l,r⟩ := w
  exact box_eq e (span_eq (by linarith) (by linarith))

lemma Clean.combine (p : Pieces Q S) (r : Clean Q S L R) (t : Clean Q S L T)
    (e : R.X = T.X) (y : Overlap R.Y T.Y) :
    Clean Q S L ⟨R.X,hull R.Y T.Y⟩ := by
  refine ⟨⟨r.fit.1,hull_le r.fit.2 t.fit.2⟩,?_,?_,hull_grid r.levels t.levels⟩
  · intro U hu meet
    have x : Overlap R.X U.X := xOverlap (P := ⟨R.X,hull R.Y T.Y⟩) meet
    rcases hull_overlap y (yOverlap meet) with a|a
    · exact r.free U hu (meet_of_overlap x a)
    · exact t.free U hu (meet_of_overlap (e ▸ x) a)
  · have z : Guard Q S R.X (fun V => T.Y.within V.Y) := e.symm ▸ t.fence
    exact guard_hull p y r.fence z

lemma Run.unique (p : Pieces Q S) (r : Run Q S L R) (t : Run Q S L T)
    (m : R.meets T) : R = T := by
  have e : R.X = T.X := span_antisymm
    (Fence.confine t.fence p r.fit (.inl r.free) m)
    (Fence.confine r.fence p t.fit (.inl t.free) (meet_symm m))
  have u := r.toClean.combine p t.toClean e (yOverlap m)
  exact (r.maximal _ u rfl (hullL _ _)).symm.trans (t.maximal _ u e (hullR _ _))

lemma runs_pieces (b : Board gx gy Q S) (L : Finset ℝ) :
    Pieces Q (runs gx L Q S) where
  sub := fun _ h => ((run_mem b).mp h).fit
  apart := fun _ h _ k => Run.unique b.pieces ((run_mem b).mp h) ((run_mem b).mp k)

end Sweep
