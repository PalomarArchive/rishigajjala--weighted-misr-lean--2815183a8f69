module

public import Sweep.Count

@[expose] public section

/-!
# Filling the complement

Using all grid ordinates makes every obstacle at a row span that row.
Consequently all open subboxes meet the existing obstacles or a run.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {L gx gy : Finset ℝ} {I J : Span} {Q R : Box} {S : Finset Box}

lemma slot (e : Ends L J) (h : I.within J) :
    ∃ Y : Span, Y.within J ∧ Ends L Y ∧ ¬ Stab L Y ∧ Overlap I Y := by
  let A := L.filter (fun y => y ≤ I.lo)
  let B := L.filter (fun y => I.lo < y)
  have u : J.lo ∈ A := mem_filter.mpr ⟨e.1,h.1⟩
  have v : J.hi ∈ B := mem_filter.mpr ⟨e.2,I.proper.trans_le h.2⟩
  let a := A.max' ⟨_,u⟩
  let b := B.min' ⟨_,v⟩
  have ma : a ∈ A := max'_mem _ _
  have mb : b ∈ B := min'_mem _ _
  have am (x) (hx : x ∈ A) : x ≤ a := le_max' _ _ hx
  have bm (x) (hx : x ∈ B) : b ≤ x := min'_le _ _ hx
  obtain ⟨l,ap⟩ := mem_filter.mp ma
  obtain ⟨r,pb⟩ := mem_filter.mp mb
  refine ⟨⟨a,b,ap.trans_lt pb⟩,⟨am _ u,bm _ v⟩,⟨l,r⟩,?_,
    overlap_of_bounds pb (ap.trans_lt I.proper)⟩
  rintro ⟨x,hx,lo,hi⟩
  rcases le_or_gt x I.lo with t|t
  · exact lo.not_ge (am x (mem_filter.mpr ⟨hx,t⟩))
  · exact hi.not_ge (bm x (mem_filter.mpr ⟨hx,t⟩))

def completion (gx gy : Finset ℝ) (Q : Box) (S : Finset Box) := S ∪ runs gx gy Q S

lemma Board.complete (b : Board gx gy Q S) :
    Board gx gy Q (completion gx gy Q S) :=
  b.add (runs_pieces b gy) (fun _ m => ((run_mem b).mp m).toClean.grid b)
    (fun _ m => ((run_mem b).mp m).free)

lemma Board.bound (b : Board gx gy Q S) :
    (completion gx gy Q S).card ≤ 4*S.card + 1 := by
  apply (card_union_le _ _).trans
  have := count_runs b b.sides.2.1
  omega

lemma Board.dense (b : Board gx gy Q S) (fit : R.within Q) :
    ∃ T ∈ completion gx gy Q S, R.meets T := by
  by_cases h : ∃ T ∈ S, R.meets T
  · obtain ⟨T,m,e⟩ := h
    exact ⟨T,mem_union_left _ m,e⟩
  obtain ⟨Y,inside,grid,clear,hit⟩ := slot b.sides.2 fit.2
  let E : Box := ⟨R.X,Y⟩
  have free : Free S E := by
    intro T mt meet
    have sub := span_unstabbed (I := Y) (yOverlap meet) clear (b.grid _ mt).2
    exact h ⟨T,mt,meet_of_overlap (xOverlap (P := E) meet) (over_sub hit sub)⟩
  obtain ⟨T,wide,e,sub⟩ := gap_exists (R := E) b ⟨fit.1,inside⟩ free
  have no : ¬ Stab gy T.Y := e.symm ▸ clear
  have fence : Fence Q S T :=
    wide.guard.up (fun U m hh => span_unstabbed hh no (b.grid U m).2)
  have clean : Clean Q S gy T := ⟨wide.fit,wide.free,fence,e.symm ▸ grid⟩
  obtain ⟨U,m,f,u⟩ := extend b clean
  have x : R.X.within U.X := f.symm ▸ sub
  have y : Y.within U.Y := (show E.Y.within U.Y from e ▸ u)
  exact ⟨U,mem_union_right _ m,meet_of_overlap (overlap_of_within x) (over_sub hit y)⟩

end Sweep
