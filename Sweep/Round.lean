module

public import Sweep.Patches

@[expose] public section

/-!
# One round for the highest rank

Together the maximal runs and the protected hulls form disjoint
containers. Every protected rectangle is either wholly inside one of
them or free of all of them. Every rectangle at the highest rank is
in the former case.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy L : Finset ℝ} {Q R T U : Box} {S A C : Finset Box}
  {d : ℕ} {rank : Span → ℕ}

def containers (gx L : Finset ℝ) (Q : Box) (S A : Finset Box) :=
  runs gx L Q S ∪ patches gx L Q S A

lemma container_size (b : Board gx gy Q S) (l : Levels Q gy A L) :
    (containers gx L Q S A).card ≤ 7*S.card+1 := by
  have c := count_runs b l.bottom
  have e : (patches gx L Q S A).card ≤ 4*S.card :=
    card_image_le.trans (count_exceptions b l)
  exact (card_union_le _ _).trans (by omega)

lemma container_pieces (b : Board gx gy Q S) (l : Levels Q gy A L) :
    Pieces Q (containers gx L Q S A) := by
  refine union_pieces (runs_pieces b L) (patches_pieces b l) ?_
  intro R m T n hit
  obtain ⟨E,e,rfl⟩ := (patch_mem b).mp m
  exact e.apart ((run_mem b).mp n).toClean b l (meetUp e.patch_ok.fit (brefl _) hit)

lemma container_grid (j : OpenTask gx gy Q S A) (l : Levels Q gy A L)
    (m : T ∈ containers gx L Q S A) : OnGrid gx gy T := by
  rcases mem_union.mp m with run|exc
  · have g := ((run_mem j.board).mp run).toClean.grid j.board
    exact ⟨g.1,span_sub_grid l.subset g.2⟩
  · obtain ⟨E,e,rfl⟩ := (patch_mem j.board).mp exc
    exact e.patch_ok.grid j

lemma container_free (b : Board gx gy Q S) (m : T ∈ containers gx L Q S A) :
    Free S T := by
  rcases mem_union.mp m with run|exc
  · exact ((run_mem b).mp run).free
  · obtain ⟨E,e,rfl⟩ := (patch_mem b).mp exc
    exact free_small e.patch_ok.fit e.gap.free

lemma container_whole (j : OpenTask gx gy Q S A) (l : Levels Q gy A L)
    (m : T ∈ containers gx L Q S A) (r : R ∈ A) (h : R.meets T) : R.within T := by
  rcases mem_union.mp m with run|exc
  · exact ((run_mem j.board).mp run).toClean.whole j l r h
  · obtain ⟨E,e,rfl⟩ := (patch_mem j.board).mp exc
    exact e.patch_ok.whole j l e r h

lemma container_cover (j : OpenTask gx gy Q S A) (r : R ∈ A) (e : Ends L R.Y) :
    ∃ T ∈ containers gx L Q S A, R.within T := by
  obtain ⟨E,g,h,x⟩ := gap_exists j.board (j.pieces.sub R r) (j.free R r)
  have levels : Ends L E.Y := h.symm ▸ e
  have f : R ∈ full A E := mem_filter.mpr ⟨r,h.symm,x⟩
  by_cases c : Fence Q S E
  · have clean : Clean Q S L E := ⟨g.fit,g.free,c,levels⟩
    obtain ⟨T,m,u,v⟩ := extend j.board clean
    refine ⟨T,mem_union_left _ m,?_,?_⟩
    · rw [u]; exact x
    · rw [← h]; exact v
  · have special : Special Q S A L E := ⟨g,levels,⟨R,f⟩,c⟩
    exact ⟨patch A E,mem_union_right _ ((patch_mem j.board).mpr ⟨E,special,rfl⟩),
      special.patch_ok.cover R f⟩

/-- The invariant passed to the next round. -/
structure Round (gx gy : Finset ℝ) (Q : Box) (S A : Finset Box)
    (d : ℕ) (rank : Span → ℕ) (C : Finset Box) : Prop where
  board : Board gx gy Q (S ∪ C)
  count : C.card ≤ 7*S.card+1
  whole : ∀ R ∈ A, ∀ T ∈ C, R.meets T → R.within T
  cover : ∀ R ∈ A, rank R.Y = d → ∃ T ∈ C, R.within T

lemma one_round (j : OpenTask gx gy Q S A) (h : Laminar d rank A) :
    ∃ C, Round gx gy Q S A d rank C := by
  have l := top_levels j h
  exact ⟨containers gx (levels d rank Q A) Q S A,
    j.board.add (container_pieces j.board l)
      (fun _ m => container_grid j l m) (fun _ m => container_free j.board m),
    container_size j.board l,fun _ r _ t => container_whole j l t r,
    fun _ r e => container_cover j r (top_ends Q r e)⟩

def pending (A C : Finset Box) := A.filter (Free C)

lemma Round.next (a : Round gx gy Q S A d rank C) (j : OpenTask gx gy Q S A) :
    OpenTask gx gy Q (S ∪ C) (pending A C) := by
  refine ⟨a.board,fun _ h => j.grid _ (mem_filter.mp h).1,
    ⟨fun _ h => j.pieces.sub _ (mem_filter.mp h).1,
     fun _ h _ m => j.pieces.apart _ (mem_filter.mp h).1 _ (mem_filter.mp m).1⟩,?_⟩
  intro R m T n
  obtain ⟨r,f⟩ := mem_filter.mp m
  exact (mem_union.mp n).elim (j.free R r T) (f T)

lemma Round.lower (a : Round gx gy Q S A (d+1) rank C)
    (h : Laminar (d+1) rank A) : Laminar d rank (pending A C) := by
  refine ⟨?_,fun _ r _ t => h.nested _ (mem_filter.mp r).1 _ (mem_filter.mp t).1,
    fun _ r _ t => h.strict _ (mem_filter.mp r).1 _ (mem_filter.mp t).1⟩
  intro R m
  obtain ⟨r,free⟩ := mem_filter.mp m
  obtain ⟨p,l⟩ := h.levels _ r
  refine ⟨p,?_⟩
  by_contra! lt
  obtain ⟨T,t,w⟩ := a.cover R r (by omega)
  exact free T t (meet_of_fit w)

lemma Round.classify (a : Round gx gy Q S A d rank C) (r : R ∈ A) :
    R ∈ pending A C ∨ ∃ T ∈ C, R.within T := by
  by_cases f : ∃ T ∈ C, R.meets T
  · obtain ⟨T,t,m⟩ := f
    exact .inr ⟨T,t,a.whole R r T t m⟩
  · exact .inl (mem_filter.mpr ⟨r,fun T t m => f ⟨T,t,m⟩⟩)

end Sweep
