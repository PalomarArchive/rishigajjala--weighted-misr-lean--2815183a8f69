module

public import Sweep.Exceptions

@[expose] public section

/-!
# Filling an exceptional gap

Take the horizontal hull of the full-height protected rectangles in
this gap. The two extremal protected rectangles prevent any shorter
one from crossing the boundary of the hull.
-/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy L : Finset ℝ} {Q R T U E : Box} {S A : Finset Box}

structure Patch (A : Finset Box) (E R : Box) : Prop where
  fit : R.within E
  height : R.Y = E.Y
  left : ∃ T ∈ A, T.Y = R.Y ∧ T.X.lo = R.X.lo
  right : ∃ T ∈ A, T.Y = R.Y ∧ T.X.hi = R.X.hi
  cover : ∀ T ∈ full A E, T.within R

lemma patch_exists (m : (full A E).Nonempty) : ∃ R, Patch A E R := by
  obtain ⟨U,u,l⟩ := exists_min_image (full A E) (fun T => T.X.lo) m
  obtain ⟨V,v,r⟩ := exists_max_image (full A E) (fun T => T.X.hi) m
  obtain ⟨u',uy,ux⟩ := mem_filter.mp u
  obtain ⟨v',vy,vx⟩ := mem_filter.mp v
  let X : Span := ⟨U.X.lo,V.X.hi,U.X.proper.trans_le (r _ u)⟩
  refine ⟨⟨X,E.Y⟩,⟨⟨ux.1,vx.2⟩,srefl _⟩,rfl,⟨U,u',uy,rfl⟩,⟨V,v',vy,rfl⟩,?_⟩
  intro T hT
  have y := (mem_filter.mp hT).2.1
  exact ⟨⟨l _ hT,r _ hT⟩,show T.Y.within E.Y by rw [y]; exact srefl _⟩

def patch (A : Finset Box) (E : Box) : Box :=
  if m : (full A E).Nonempty then Classical.choose (patch_exists m) else E

lemma Special.patch_ok (e : Special Q S A L E) : Patch A E (patch A E) := by
  rw [patch,dite_eq_left e.occupied]
  exact Classical.choose_spec (patch_exists e.occupied)

lemma Patch.grid (p : Patch A E R) (job : OpenTask gx gy Q S A) :
    OnGrid gx gy R := by
  obtain ⟨T,m,e,l⟩ := p.left
  obtain ⟨U,n,_,r⟩ := p.right
  exact ⟨⟨l ▸ (job.grid _ m).1.1,r ▸ (job.grid _ n).1.2⟩,e ▸ (job.grid _ m).2⟩

lemma Patch.whole (p : Patch A E R) (job : OpenTask gx gy Q S A)
    (l : Levels Q gy A L) (e : Special Q S A L E)
    (t : T ∈ A) (m : T.meets R) : T.within R := by
  have level : Ends L R.Y := p.height.symm ▸ e.levels
  have vy := span_unstabbed (yOverlap m) (l.clear T t) level
  have tx := overlap_iff.mp (xOverlap m)
  have wall (U) (u : U ∈ A) (same : U.Y = R.Y) (x : Overlap T.X U.X) : T = U := by
    apply job.pieces.apart T t U u
    exact meet_of_overlap x (same.symm ▸ yOverlap m)
  refine ⟨⟨?_,?_⟩,vy⟩
  · obtain ⟨U,u,y,x⟩ := p.left
    apply le_of_not_gt
    intro lt
    have ox := overlap_of_bounds (lt.trans (x.symm.trans_lt U.X.proper))
      (x.trans_lt tx.2)
    have eq := wall U u y ox
    exact lt.ne ((congrArg (fun Z => Z.X.lo) eq).trans x)
  · obtain ⟨U,u,y,x⟩ := p.right
    apply le_of_not_gt
    intro lt
    have ox := overlap_of_bounds (tx.1.trans_eq x.symm)
      (U.X.proper.trans (x.trans_lt lt))
    have eq := wall U u y ox
    exact lt.ne ((congrArg (fun Z => Z.X.hi) eq).trans x).symm

def patches (gx L : Finset ℝ) (Q : Box) (S A : Finset Box) :=
  (exceptions gx L Q S A).image (patch A)

lemma patch_mem (b : Board gx gy Q S) :
    R ∈ patches gx L Q S A ↔ ∃ E, Special Q S A L E ∧ patch A E = R := by
  unfold patches
  rw [mem_image]
  exact exists_congr (fun _ => and_congr_left' (exc_mem b))

lemma patches_pieces (b : Board gx gy Q S) (l : Levels Q gy A L) :
    Pieces Q (patches gx L Q S A) := by
  constructor
  · intro R m
    obtain ⟨E,e,rfl⟩ := (patch_mem b).mp m
    exact btrans e.patch_ok.fit e.gap.fit
  · intro R m T n hit
    obtain ⟨E,e,rfl⟩ := (patch_mem b).mp m
    obtain ⟨H,h,rfl⟩ := (patch_mem b).mp n
    have eq := (exceptions_pieces b l).apart E ((exc_mem b).mpr e)
      H ((exc_mem b).mpr h) (meetUp e.patch_ok.fit h.patch_ok.fit hit)
    exact congrArg (patch A) eq

end Sweep
