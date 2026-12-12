module

public import Sweep.Levels

@[expose] public section

/-!
# The exceptions at one rank

A maximal gap not bounded by two full-height guards is charged to one
side of a partial obstacle and one of its two vertical endpoints. Such a
charge identifies the gap, since it identifies its height and then the
horizontal interval. This accounts for at most four exceptions per obstacle.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy L : Finset ℝ} {Q R T U : Box} {S A : Finset Box}

structure Special (Q : Box) (S A : Finset Box) (L : Finset ℝ) (R : Box) : Prop where
  gap : Gap Q S R
  levels : Ends L R.Y
  occupied : (full A R).Nonempty
  missing : ¬ Fence Q S R

def exceptions (gx L : Finset ℝ) (Q : Box) (S A : Finset Box) :=
  (boxes gx L).filter (Special Q S A L)

lemma exc_mem (b : Board gx gy Q S) :
    R ∈ exceptions gx L Q S A ↔ Special Q S A L R :=
  mem_filter.trans ⟨And.right,fun e => ⟨mem_boxes.mpr
    ⟨e.gap.guard.grid b,e.levels⟩,e⟩⟩

lemma exceptions_pieces (b : Board gx gy Q S) (l : Levels Q gy A L) :
    Pieces Q (exceptions gx L Q S A) := by
  refine ⟨fun _ h => ((exc_mem b).mp h).gap.fit,?_⟩
  intro R hr T ht meet
  have u := (exc_mem b).mp hr
  have v := (exc_mem b).mp ht
  have e := span_antisymm
    (span_unstabbed (yOverlap meet) (l.plain u.occupied) v.levels)
    (span_unstabbed (over_symm (yOverlap meet)) (l.plain v.occupied) u.levels)
  exact v.gap.unique u.gap b.pieces (xOverlap meet) e

/-- A clean run and an exceptional gap cannot overlap. In the row of
the gap they would have to be the same maximal horizontal interval. -/
lemma Special.apart (e : Special Q S A L R) (c : Clean Q S L T)
    (b : Board gx gy Q S) (l : Levels Q gy A L) : ¬ R.meets T := by
  intro meet
  have y := span_unstabbed (yOverlap meet) (l.plain e.occupied) c.levels
  let U : Box := ⟨T.X,R.Y⟩
  have uf : U.within T := ⟨srefl _,y⟩
  have u : Fence Q S U := c.fence.up (fun _ _ h => strans y h)
  have g := Gap.ofFence u (btrans uf c.fit) (free_small uf c.free)
  have eq : R = U := g.unique e.gap b.pieces (xOverlap (Q := T) meet) rfl
  exact e.missing (eq.symm ▸ u)

def chargeAt (left low : Bool) (R T : Box) :=
  (if left then T.X.hi = R.X.lo else T.X.lo = R.X.hi) ∧
  R.Y.hit (if low then T.Y.lo else T.Y.hi)

lemma Special.charge (e : Special Q S A L R) :
    (∃ T ∈ S, chargeAt true true R T) ∨ (∃ T ∈ S, chargeAt true false R T) ∨
    (∃ T ∈ S, chargeAt false true R T) ∨ (∃ T ∈ S, chargeAt false false R T) := by
  by_cases left : ∃ T ∈ S, T.X.hi = R.X.lo ∧ Overlap R.Y T.Y ∧ ¬ R.Y.within T.Y
  · obtain ⟨T,m,u,h,part⟩ := left
    rcases endpoint_of_partial h part with a|a
    · exact .inl ⟨T,m,u,a⟩
    · exact .inr (.inl ⟨T,m,u,a⟩)
  by_cases right : ∃ T ∈ S, T.X.lo = R.X.hi ∧ Overlap R.Y T.Y ∧ ¬ R.Y.within T.Y
  · obtain ⟨T,m,u,h,part⟩ := right
    rcases endpoint_of_partial h part with a|a
    · exact .inr (.inr (.inl ⟨T,m,u,a⟩))
    · exact .inr (.inr (.inr ⟨T,m,u,a⟩))
  exfalso
  apply e.missing
  constructor
  · rcases e.gap.guard.left with w|⟨T,m,u,h⟩
    · exact .inl w
    · exact .inr ⟨T,m,u,Classical.byContradiction fun n => left ⟨T,m,u,h,n⟩⟩
  · rcases e.gap.guard.right with w|⟨T,m,u,h⟩
    · exact .inl w
    · exact .inr ⟨T,m,u,Classical.byContradiction fun n => right ⟨T,m,u,h,n⟩⟩

lemma count_exceptions (b : Board gx gy Q S) (l : Levels Q gy A L) :
    (exceptions gx L Q S A).card ≤ 4*S.card := by
  have pcs := exceptions_pieces b l
  have cnt (left low : Bool) :
      Tally (exceptions gx L Q S A) (fun R => ∃ T ∈ S, chargeAt left low R T) S.card := by
    apply tally_by
    intro R hr T ht U _ a c
    have h : Overlap R.X T.X := by
      cases left
      · exact over_hi (a.1.symm.trans c.1)
      · exact over_lo (a.1.symm.trans c.1)
    exact pcs.apart R hr T ht (meet_of_overlap h ⟨_,a.2,c.2⟩)
  have total := ((cnt true true).either ((cnt true false).either
    ((cnt false true).either (cnt false false)))).finish
    (fun R m => ((exc_mem b).mp m).charge)
  exact total.trans (by omega)

end Sweep
