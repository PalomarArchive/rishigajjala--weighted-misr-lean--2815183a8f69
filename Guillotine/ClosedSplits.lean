module

public import GuillotineStatement
public import Guillotine.Geometry
public import RectangleModel

@[expose] public section

/-!
# Strict separation in the original coordinates

Any strict slicing witness certifies closed disjointness, even for
degenerate rectangles. In the positive-area case, the same cuts give
a slicing witness in the ordinary unlabelled geometric model.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
open MWISR

variable {s U V T : Family} {R : Rectangles} {w : Values} {i j : ℕ} {d : Bool} {p : ℝ}
variable {A B : Finset Rect} {a b : Rect}

theorem ClosedCut.miss (h : ClosedCut R d p U V) (u : i ∈ U) (v : j ∈ V) :
    ¬ (R i).Meets (R j) := by
  rintro ⟨x,hi,hj⟩
  have e := (h.1 i u).trans (h.2 j v)
  cases d
  · exact not_le_of_gt e (hj.2.1.trans hi.2.2)
  · exact not_le_of_gt e (hj.1.1.trans hi.1.2)

theorem ClosedSep.disjoint (h : ClosedSep R T) :
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ (R i).Meets (R j) := by
  induction h with
  | leaf sm =>
    intro i hi j hj e
    exact (e (card_le_one.mp sm i hi j hj)).elim
  | split _ _ cut _ _ l r =>
    intro i hi j hj e
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · exact l _ u _ v e
    · exact cut.miss u v
    · rintro ⟨x,hx,hy⟩
      exact cut.miss v u ⟨x,hy,hx⟩
    · exact r _ u _ v e

theorem ClosedSep.packed (h : ClosedSep R T) (sub : T ⊆ s) : T ∈ packings s R :=
  mem_filter.mpr ⟨mem_powerset.mpr sub,h.disjoint⟩

/-- Strict pairwise inequalities across a finite split have a single
witness line, strictly between the extreme sides. -/
theorem ClosedSep.join (d : Bool) (l : ClosedSep R U) (r : ClosedSep R V)
    (strict : ∀ i ∈ U, ∀ j ∈ V, (closedAxis R d i).hi < (closedAxis R d j).lo) :
    ClosedSep R (U ∪ V) := by
  rcases U.eq_empty_or_nonempty with u|u
  · rw [u,empty_union]
    exact r
  rcases V.eq_empty_or_nonempty with v|v
  · rw [v,union_empty]
    exact l
  obtain ⟨i,hi,m⟩ := U.exists_max_image (fun i => (closedAxis R d i).hi) u
  obtain ⟨j,hj,n⟩ := V.exists_min_image (fun j => (closedAxis R d j).lo) v
  let x := ((closedAxis R d i).hi + (closedAxis R d j).lo)/2
  have h := strict i hi j hj
  have a : (closedAxis R d i).hi < x := by unfold x; linarith
  have b : x < (closedAxis R d j).lo := by unfold x; linarith
  exact ClosedSep.split d x
    ⟨fun _ e => (m _ e).trans_lt a,fun _ e => b.trans_le (n _ e)⟩ l r

/-- A direct interval conversion. Its default branch is never used
on positive-area inputs. -/
def directInterval (I : Seg) : Iv :=
  if h : I.lo < I.hi then ⟨I.lo,I.hi,h⟩ else ⟨I.lo,I.lo+1,lt_add_one _⟩

def directRect (R : Rectangles) (i : ℕ) : Rect :=
  ⟨directInterval (R i).X,directInterval (R i).Y⟩

theorem ClosedSep.direct (h : ClosedSep R T) (pos : ∀ i ∈ T, (R i).PositiveArea) :
    Sep (T.image (directRect R)) := by
  induction h with
  | leaf sm => exact Sep.leaf (card_image_le.trans sm)
  | split d p cut _ _ l r =>
    have l' := l (fun i e => pos i (mem_union_left _ e))
    have r' := r (fun i e => pos i (mem_union_right _ e))
    rw [image_union]
    cases d
    · refine Sep.horizontal p ⟨?_,?_⟩ l' r'
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        simp only [directRect,directInterval,dite_eq_left (pos i (mem_union_left _ hi)).2]
        exact (cut.1 i hi).le
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        simp only [directRect,directInterval,dite_eq_left (pos i (mem_union_right _ hi)).2]
        exact (cut.2 i hi).le
    · refine Sep.vertical p ⟨?_,?_⟩ l' r'
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        simp only [directRect,directInterval,dite_eq_left (pos i (mem_union_left _ hi)).1]
        exact (cut.1 i hi).le
      · intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        simp only [directRect,directInterval,dite_eq_left (pos i (mem_union_right _ hi)).1]
        exact (cut.2 i hi).le

end Guillotine
