module

public import Sweep.Runs

@[expose] public section

/-!
# Counting the runs

Instead of ordering all changes in the active set, charge the bottom
edge of a maximal run. A side guard starts there, an obstacle immediately
below prevents extension, or the run contains the bottom left corner
of the board in its closure. Each obstacle takes at most three charges.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

def Tally (F : Finset Box) (p : Box → Prop) (bound : ℕ) : Prop :=
  ∀ A ⊆ F, (∀ R ∈ A, p R) → A.card ≤ bound

variable {Q R T U : Box} {F S : Finset Box} {p q : Box → Prop}
  {a b : ℕ} {gx gy L : Finset ℝ} {z u v : ℝ}

lemma Tally.either (e : Tally F p a) (f : Tally F q b) :
    Tally F (fun R => p R ∨ q R) (a+b) := by
  intro A sub all
  rw [← card_filter_add_card_filter_not (s := A) p]
  apply Nat.add_le_add
  · exact e _ ((filter_subset _ _).trans sub) (fun _ h => (mem_filter.mp h).2)
  · exact f _ ((filter_subset _ _).trans sub) (fun R h =>
      (all R (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)

lemma Tally.finish (e : Tally F p a) (all : ∀ R ∈ F, p R) : F.card ≤ a :=
  e _ (Subset.refl _) all

lemma tally_by (rel : Box → Box → Prop)
    (unique : ∀ R ∈ F, ∀ T ∈ F, ∀ U ∈ S, rel R U → rel T U → R = T) :
    Tally F (fun R => ∃ U ∈ S, rel R U) S.card := by
  intro A sub all
  let pay (U : Box) := A.filter (fun R => rel R U)
  have cnt (U) (hU : U ∈ S) : (pay U).card ≤ 1 := by
    apply card_le_one.mpr
    intro R hR T hT
    obtain ⟨m,e⟩ := mem_filter.mp hR
    obtain ⟨n,f⟩ := mem_filter.mp hT
    exact unique _ (sub m) _ (sub n) U hU e f
  have covered : A ⊆ S.biUnion pay := by
    intro R hR
    obtain ⟨U,m,e⟩ := all R hR
    exact mem_biUnion.mpr ⟨U,m,mem_filter.mpr ⟨hR,e⟩⟩
  exact (card_le_card covered).trans (card_biUnion_le.trans
    ((sum_le_sum cnt).trans (by simp)))

/-- The lowest allowed level at or above a given ordinate. -/
def First (L : Finset ℝ) (z u : ℝ) := z ≤ u ∧ ∀ y ∈ L, z ≤ y → u ≤ y

lemma First.unique (a : First L z u) (b : First L z v) (hu : u ∈ L)
    (hv : v ∈ L) : u = v := le_antisymm (a.2 v hv b.1) (b.2 u hu a.1)

def Corner (Q R : Box) := R.X.lo = Q.X.lo ∧ R.Y.lo = Q.Y.lo
def NewLeft (L : Finset ℝ) (R T : Box) :=
  T.X.hi = R.X.lo ∧ First L T.Y.lo R.Y.lo
def NewRight (L : Finset ℝ) (R T : Box) :=
  T.X.lo = R.X.hi ∧ First L T.Y.lo R.Y.lo
def Below (L : Finset ℝ) (R T : Box) :=
  T.X.within R.X ∧ First L T.Y.hi R.Y.lo

lemma Run.start (pcs : Pieces Q S) (bottom : Q.Y.lo ∈ L) (r : Run Q S L R) :
    Corner Q R ∨ (∃ T ∈ S, NewLeft L R T) ∨ (∃ T ∈ S, NewRight L R T) ∨
      (∃ T ∈ S, Below L R T) := by
  by_cases low : R.Y.lo = Q.Y.lo
  · rcases r.fence.left with w|⟨T,m,e,g⟩
    · exact .inl ⟨w,low⟩
    · exact .inr (.inl ⟨T,m,e,g.1,fun _ _ lt => low.le.trans ((pcs.sub _ m).2.1.trans lt)⟩)
  have lt : Q.Y.lo < R.Y.lo := lt_of_le_of_ne r.fit.2.1 (Ne.symm low)
  let A := L.filter (fun y => y < R.Y.lo)
  have hq : Q.Y.lo ∈ A := mem_filter.mpr ⟨bottom,lt⟩
  let y := A.max' ⟨_,hq⟩
  have my : y ∈ A := max'_mem _ _
  obtain ⟨inY,less⟩ := mem_filter.mp my
  have prev (z) (m : z ∈ L) (l : z < R.Y.lo) : z ≤ y :=
    le_max' A z (mem_filter.mpr ⟨m,l⟩)
  have first (z) (l : y < z) (u : z ≤ R.Y.lo) : First L z R.Y.lo :=
    ⟨u,fun _ m a => le_of_not_gt fun e => l.not_ge (a.trans (prev _ m e))⟩
  by_cases left : ∃ T ∈ S, NewLeft L R T
  · exact .inr (.inl left)
  by_cases right : ∃ T ∈ S, NewRight L R T
  · exact .inr (.inr (.inl right))
  let E : Box := ⟨R.X,⟨y,R.Y.hi,less.trans R.Y.proper⟩⟩
  have sides : Fence Q S E := by
    constructor
    · rcases r.fence.left with w | ⟨T,m,e,g⟩
      · exact .inl w
      · exact .inr ⟨T,m,e,le_of_not_gt fun h => left ⟨T,m,e,first _ h g.1⟩,g.2⟩
    · rcases r.fence.right with w | ⟨T,m,e,g⟩
      · exact .inl w
      · exact .inr ⟨T,m,e,le_of_not_gt fun h => right ⟨T,m,e,first _ h g.1⟩,g.2⟩
  have blocked : ∃ T ∈ S, E.meets T := by
    by_contra empty
    have c : Clean Q S L E :=
      ⟨⟨r.fit.1,prev _ bottom lt,r.fit.2.2⟩,
        fun T m h => empty ⟨T,m,h⟩,sides,inY,r.levels.2⟩
    have eq := r.maximal E c rfl ⟨less.le,le_rfl⟩
    exact less.ne (congrArg (fun p => p.Y.lo) eq)
  obtain ⟨T,m,meet⟩ := blocked
  have sub : T.X.within R.X :=
    Fence.confine (T := E) sides pcs (pcs.sub _ m) (.inr m) (meet_symm meet)
  have no : ¬ Overlap T.Y R.Y := fun h => r.free T m
    (meet_symm (meet_of_overlap (overlap_of_within sub) h))
  obtain ⟨l,h⟩ := overlap_iff.mp (yOverlap meet)
  have endY : T.Y.hi ≤ R.Y.lo := (before_or_after no).resolve_right h.not_ge
  exact .inr (.inr (.inr ⟨T,m,sub,first _ l endY⟩))

lemma count_runs (board : Board gx gy Q S) (bottom : Q.Y.lo ∈ L) :
    (runs gx L Q S).card ≤ 3*S.card+1 := by
  let F := runs gx L Q S
  have pcs := runs_pieces board L
  have level (R) (m : R ∈ F) := ((run_mem board).mp m).levels.1
  have corner : Tally F (Corner Q) 1 := by
    intro A sub all
    apply card_le_one.mpr
    intro R hr T ht
    exact pcs.apart R (sub hr) T (sub ht) (meet_of_overlap
      (over_lo ((all R hr).1.trans (all T ht).1.symm))
      (over_lo ((all R hr).2.trans (all T ht).2.symm)))
  have left : Tally F (fun R => ∃ T ∈ S, NewLeft L R T) S.card := by
    apply tally_by
    intro R mr T mt U _ a b
    exact pcs.apart R mr T mt (meet_of_overlap
      (over_lo (a.1.symm.trans b.1))
      (over_lo (a.2.unique b.2 (level _ mr) (level _ mt))))
  have right : Tally F (fun R => ∃ T ∈ S, NewRight L R T) S.card := by
    apply tally_by
    intro R mr T mt U _ a b
    exact pcs.apart R mr T mt (meet_of_overlap
      (over_hi (a.1.symm.trans b.1))
      (over_lo (a.2.unique b.2 (level _ mr) (level _ mt))))
  have below : Tally F (fun R => ∃ T ∈ S, Below L R T) S.card := by
    apply tally_by
    intro R mr T mt U _ a b
    exact pcs.apart R mr T mt (meet_of_overlap
      (over_sub (over_symm (overlap_of_within a.1)) b.1)
      (over_lo (a.2.unique b.2 (level _ mr) (level _ mt))))
  have bound := (corner.either (left.either (right.either below))).finish
    (fun R m => Run.start board.pieces bottom ((run_mem board).mp m))
  exact bound.trans (by omega)

end Sweep
