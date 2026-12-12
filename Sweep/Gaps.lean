module

public import Sweep.Core

@[expose] public section

/-!
# Maximal horizontal gaps

A gap avoids every obstacle throughout its height. Its two ends are
supported by the board walls or by obstacles overlapping the height.
The latter need not span the whole height yet.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy L : Finset ℝ} {Q R T U : Box} {X Y : Span} {S : Finset Box}
  {p q : Box → Prop}

structure Guard (Q : Box) (S : Finset Box) (X : Span) (p : Box → Prop) : Prop where
  left : X.lo = Q.X.lo ∨ ∃ T ∈ S, T.X.hi = X.lo ∧ p T
  right : X.hi = Q.X.hi ∨ ∃ T ∈ S, T.X.lo = X.hi ∧ p T

abbrev Fence (Q : Box) (S : Finset Box) (R : Box) :=
  Guard Q S R.X (fun T => R.Y.within T.Y)

structure Gap (Q : Box) (S : Finset Box) (R : Box) : Prop where
  fit : R.within Q
  free : Free S R
  guard : Guard Q S R.X (fun T => Overlap R.Y T.Y)

lemma Guard.up (g : Guard Q S X p) (imp : ∀ T ∈ S, p T → q T) : Guard Q S X q := by
  constructor
  · rcases g.left with e | ⟨T,h,e,a⟩
    · exact .inl e
    · exact .inr ⟨T,h,e,imp T h a⟩
  · rcases g.right with e | ⟨T,h,e,a⟩
    · exact .inl e
    · exact .inr ⟨T,h,e,imp T h a⟩

lemma Guard.grid (g : Guard Q S X p) (b : Board gx gy Q S) : Ends gx X := by
  constructor
  · rcases g.left with e | ⟨T,h,e,_⟩
    · exact e.symm ▸ b.sides.1.1
    · exact e ▸ (b.grid _ h).1.2
  · rcases g.right with e | ⟨T,h,e,_⟩
    · exact e.symm ▸ b.sides.1.2
    · exact e ▸ (b.grid _ h).1.1

/-- Any object in this gap is confined by both its sides. When that
object itself is an obstacle, it cannot be one of the two guards. -/
lemma Guard.confine (g : Guard Q S X p) (pcs : Pieces Q S)
    (fit : R.within Q) (ok : Free S R ∨ R ∈ S)
    (x : Overlap R.X X) (y : ∀ T ∈ S, p T → Overlap R.Y T.Y) :
    R.X.within X := by
  obtain ⟨l,r⟩ := overlap_iff.mp x
  have block (T) (ht : T ∈ S) (h : p T) (ne : R ≠ T) : ¬ Overlap R.X T.X := by
    intro hit
    have meet := meet_of_overlap hit (y T ht h) (P := R) (Q := T)
    rcases ok with f | m
    · exact f T ht meet
    · exact ne (pcs.apart R m T ht meet)
  constructor
  · rcases g.left with e | ⟨T,m,e,h⟩
    · exact e.le.trans fit.1.1
    · have ne : R ≠ T := by rintro rfl; exact r.ne e.symm
      have z := (before_or_after (block T m h ne)).resolve_left (by
        have := T.X.proper
        linarith)
      exact e.ge.trans z
  · rcases g.right with e | ⟨T,m,e,h⟩
    · exact fit.1.2.trans e.ge
    · have ne : R ≠ T := by rintro rfl; exact l.ne e
      have z := (before_or_after (block T m h ne)).resolve_right (by
        have := T.X.proper
        linarith)
      exact z.trans e.le

lemma Fence.confine (g : Fence Q S T) (pcs : Pieces Q S)
    (fit : R.within Q) (ok : Free S R ∨ R ∈ S) (meet : R.meets T) :
    R.X.within T.X :=
  Guard.confine g pcs fit ok (xOverlap meet)
    (fun _ _ h => over_sub (yOverlap meet) h)

lemma Gap.confine (g : Gap Q S T) (pcs : Pieces Q S)
    (fit : R.within Q) (ok : Free S R) (x : Overlap R.X T.X)
    (y : R.Y = T.Y) : R.X.within T.X :=
  g.guard.confine pcs fit (.inl ok) x (fun _ _ h => y.symm ▸ h)

lemma Gap.unique (g : Gap Q S T) (h : Gap Q S R) (pcs : Pieces Q S)
    (x : Overlap R.X T.X) (y : R.Y = T.Y) : R = T :=
  box_eq (span_antisymm (g.confine pcs h.fit h.free x y)
    (h.confine pcs g.fit g.free (over_symm x) y.symm)) y

lemma Gap.ofFence (f : Fence Q S T) (fit : T.within Q) (ok : Free S T) :
    Gap Q S T :=
  ⟨fit,ok,f.up (fun _ _ h => overlap_of_within h)⟩

/-- Find the nearest obstruction or wall to each side. -/
lemma gap_exists (board : Board gx gy Q S) (fit : R.within Q) (free : Free S R) :
    ∃ T : Box, Gap Q S T ∧ T.Y = R.Y ∧ R.X.within T.X := by
  let left (x : ℝ) :=
    x = Q.X.lo ∨ ∃ T ∈ S, T.X.hi = x ∧ Overlap R.Y T.Y
  let right (x : ℝ) :=
    x = Q.X.hi ∨ ∃ T ∈ S, T.X.lo = x ∧ Overlap R.Y T.Y
  let A := gx.filter (fun x => x ≤ R.X.lo ∧ left x)
  let B := gx.filter (fun x => R.X.hi ≤ x ∧ right x)
  have la : Q.X.lo ∈ A := mem_filter.mpr ⟨board.sides.1.1, fit.1.1,.inl rfl⟩
  have rb : Q.X.hi ∈ B := mem_filter.mpr ⟨board.sides.1.2, fit.1.2,.inl rfl⟩
  let a := A.max' ⟨_,la⟩
  let b := B.min' ⟨_,rb⟩
  have ma : a ∈ A := max'_mem _ _
  have mb : b ∈ B := min'_mem _ _
  have lmax (x) (m : x ∈ A) : x ≤ a := le_max' _ _ m
  have rmin (x) (m : x ∈ B) : b ≤ x := min'_le _ _ m
  obtain ⟨_,p,g⟩ := mem_filter.mp ma
  obtain ⟨_,q,f⟩ := mem_filter.mp mb
  let I : Span := ⟨a,b,(p.trans_lt R.X.proper).trans_le q⟩
  refine ⟨⟨I,R.Y⟩,⟨⟨⟨lmax _ la,rmin _ rb⟩,fit.2⟩,?_,⟨g,f⟩⟩,rfl,p,q⟩
  intro T ht meet
  have y : Overlap R.Y T.Y := yOverlap (P := ⟨I,R.Y⟩) meet
  have no : ¬Overlap R.X T.X := fun h => free _ ht (meet_of_overlap h y)
  obtain ⟨l,r⟩ := overlap_iff.mp (xOverlap meet)
  rcases before_or_after no with h|h
  · exact r.not_ge (rmin _ (mem_filter.mpr
      ⟨(board.grid _ ht).1.1,h,.inr ⟨T,ht,rfl,y⟩⟩))
  · exact l.not_ge (lmax _ (mem_filter.mpr
      ⟨(board.grid _ ht).1.2,h,.inr ⟨T,ht,rfl,y⟩⟩))

end Sweep
