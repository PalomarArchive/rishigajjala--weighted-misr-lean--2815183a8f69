module

public import Sweep.Count

@[expose] public section

/-! Allowed levels, chosen at the endpoints of the current highest-rank
protected intervals. None can pass through any protected interval. -/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy L : Finset ℝ} {Q R T : Box} {S A : Finset Box}
  {d : ℕ} {rank : Span → ℕ}

structure Levels (Q : Box) (gy : Finset ℝ) (A : Finset Box) (L : Finset ℝ) : Prop where
  subset : L ⊆ gy
  bottom : Q.Y.lo ∈ L
  clear : ∀ R ∈ A, ¬ Stab L R.Y

def highest (d : ℕ) (rank : Span → ℕ) (A : Finset Box) :=
  A.filter fun R => rank R.Y = d

def levels (d : ℕ) (rank : Span → ℕ) (Q : Box) (A : Finset Box) :=
  insert Q.Y.lo (insert Q.Y.hi
    (((highest d rank A).image fun R => R.Y.lo) ∪
     ((highest d rank A).image fun R => R.Y.hi)))

lemma top_ends (Q : Box) (m : R ∈ A) (h : rank R.Y = d) :
    Ends (levels d rank Q A) R.Y := by
  have top : R ∈ highest d rank A := mem_filter.mpr ⟨m,h⟩
  exact ⟨mem_insert_of_mem (mem_insert_of_mem
    (mem_union_left _ (mem_image_of_mem _ top))),
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ top)))⟩

lemma Laminar.enclosed (h : Laminar d rank A) (r : R ∈ A)
    (t : T ∈ highest d rank A) (m : Overlap R.Y T.Y) : R.Y.within T.Y := by
  obtain ⟨mem,eq⟩ := mem_filter.mp t
  rcases h.nested R r T mem m with a|a
  · exact a
  by_cases e : T.Y = R.Y
  · exact e ▸ srefl _
  have lt := h.strict T mem R r a e
  have le := (h.levels R r).2
  omega

lemma top_levels (job : OpenTask gx gy Q S A) (h : Laminar d rank A) :
    Levels Q gy A (levels d rank Q A) := by
  refine ⟨?_,mem_insert_self _ _,?_⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|m
    · exact job.board.sides.2.1
    rcases mem_insert.mp m with rfl|m
    · exact job.board.sides.2.2
    rcases mem_union.mp m with l|r
    · obtain ⟨T,mt,rfl⟩ := mem_image.mp l
      exact (job.grid T (mem_filter.mp mt).1).2.1
    · obtain ⟨T,mt,rfl⟩ := mem_image.mp r
      exact (job.grid T (mem_filter.mp mt).1).2.2
  · intro R hr
    rintro ⟨y,hy,hit⟩
    rcases mem_insert.mp hy with rfl|m
    · exact lt_irrefl _ (shup (job.pieces.sub R hr).2 hit).1
    rcases mem_insert.mp m with rfl|m
    · exact lt_irrefl _ (shup (job.pieces.sub R hr).2 hit).2
    rcases mem_union.mp m with l|r
    · obtain ⟨T,mt,rfl⟩ := mem_image.mp l
      have e := h.enclosed hr mt (overlap_of_bounds (hit.1.trans T.Y.proper) hit.2)
      exact hit.1.not_ge e.1
    · obtain ⟨T,mt,rfl⟩ := mem_image.mp r
      have e := h.enclosed hr mt (overlap_of_bounds hit.1 (T.Y.proper.trans hit.2))
      exact hit.2.not_ge e.2

lemma Levels.contain (l : Levels Q gy A L) (r : R ∈ A)
    (e : Ends L T.Y) (hit : Overlap R.Y T.Y) : R.Y.within T.Y :=
  span_unstabbed hit (l.clear _ r) e

/-- Full-height protected rectangles in one gap. -/
def full (A : Finset Box) (T : Box) :=
  A.filter fun R => R.Y = T.Y ∧ R.X.within T.X

lemma Levels.plain (l : Levels Q gy A L) (m : (full A T).Nonempty) : ¬ Stab L T.Y := by
  obtain ⟨R,hR⟩ := m
  obtain ⟨a,e,_⟩ := mem_filter.mp hR
  exact e ▸ l.clear R a

/-- Ordinary clean runs never cut through a protected rectangle. -/
lemma Clean.whole (c : Clean Q S L T) (job : OpenTask gx gy Q S A)
    (l : Levels Q gy A L) (r : R ∈ A) (m : R.meets T) : R.within T :=
  ⟨Fence.confine c.fence job.board.pieces (job.pieces.sub R r)
    (.inl (job.free R r)) m,span_unstabbed (yOverlap m) (l.clear _ r) c.levels⟩

end Sweep
