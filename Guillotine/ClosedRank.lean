module

public import Guillotine.ClosedSplits
public import Guillotine.DPGrid
public import OpenInput.Rank

@[expose] public section

/-!
# Strictly separated endpoint ranks

We use exactly the widening from OpenInput, whose endpoints are
`4 rank(lo)` and `4 rank(hi)+2`. Thus even a singleton closed interval
gets positive length. A boundary cut between two of the ranked intervals
forces a strict inequality of the corresponding original endpoints.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
open MWISR

variable {s U V T : Family} {R : Rectangles} {w : Values} {i j : ℕ} {d : Bool} {p : ℝ}
variable {A B : Finset Rect} {a b : Rect}
namespace ClosedGrid
open GridMW (endpoints Xends Yends marker mark_sep mark_mono)
open OpenInput (widen widened end_mem)
open GridDP (proj)

def interval (X : Finset ℝ) (I : Seg) : Iv :=
  ⟨(widen X I).lo,(widen X I).hi,by
    change marker X I.lo - 1 < marker X I.hi + 1
    linarith [mark_mono X I.good]⟩

def embed (s : Family) (R : Rectangles) (i : ℕ) : Rect :=
  ⟨interval (Xends s R) (R i).X,interval (Yends s R) (R i).Y⟩

def asBox (a : Rect) : Box :=
  ⟨⟨a.x.l,a.x.r,a.x.pos.le⟩,⟨a.y.l,a.y.r,a.y.pos.le⟩⟩

theorem embed_widened (R : Rectangles) (hi : i ∈ s) :
    asBox (embed s R i) = widened s R i := by
  rw [widened,ite_eq_left hi]
  rfl

theorem small (R : Rectangles) (hi : i ∈ s) :
    OpenInput.Small s.card (asBox (embed s R i)) := by
  rw [embed_widened R hi]
  exact OpenInput.widened_small _ _ _

theorem proj_embed (s : Family) (R : Rectangles) (d : Bool) (i : ℕ) :
    proj d (embed s R i) = interval (endpoints s (closedAxis R d)) (closedAxis R d i) := by
  cases d <;> rfl

theorem split_iff (R : Rectangles) (d : Bool) (hi : i ∈ s) (j : ℕ) :
    (proj d (embed s R i)).r ≤ (proj d (embed s R j)).l ↔
      (closedAxis R d i).hi < (closedAxis R d j).lo := by
  rw [proj_embed,proj_embed]
  let X := endpoints s (closedAxis R d)
  change marker X (closedAxis R d i).hi + 1 ≤ marker X (closedAxis R d j).lo - 1 ↔ _
  constructor
  · intro e
    by_contra! g
    linarith [mark_mono X g]
  · intro e
    have m : (closedAxis R d i).hi ∈ X := end_mem _ hi
    linarith [mark_sep m e]

private theorem no_meet (X Y : Box) :
    ¬ X.Meets Y ↔
      ((X.X.hi < Y.X.lo ∨ Y.X.hi < X.X.lo) ∨ (X.Y.hi < Y.Y.lo ∨ Y.Y.hi < X.Y.lo)) := by
  constructor
  · intro h
    by_contra! e
    have hX := X.X.good
    have hY := X.Y.good
    have kX := Y.X.good
    have kY := Y.Y.good
    exact h ⟨(max X.X.lo Y.X.lo,max X.Y.lo Y.Y.lo),
      ⟨⟨le_max_left _ _,max_le hX e.1.1⟩,le_max_left _ _,max_le hY e.2.1⟩,
      ⟨le_max_right _ _,max_le e.1.2 kX⟩,le_max_right _ _,max_le e.2.2 kY⟩
  · rintro ((h|h)|(h|h)) ⟨p,x,y⟩
    · exact not_le_of_gt h (y.1.1.trans x.1.2)
    · exact not_le_of_gt h (x.1.1.trans y.1.2)
    · exact not_le_of_gt h (y.2.1.trans x.2.2)
    · exact not_le_of_gt h (x.2.1.trans y.2.2)

theorem apart_iff (R : Rectangles) (hi : i ∈ s) (hj : j ∈ s) :
    (embed s R i).Apart (embed s R j) ↔ ¬ (R i).Meets (R j) := by
  rw [no_meet]
  exact or_congr
    (or_congr (split_iff R true hi j) (split_iff R true hj i))
    (or_congr (split_iff R false hi j) (split_iff R false hj i))

theorem image_packing (h : T ∈ packings s R) : Packing (T.image (embed s R)) := by
  obtain ⟨sub,sep⟩ := mem_filter.mp h
  rw [mem_powerset] at sub
  intro a ha b hb ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact (apart_iff R (sub hi) (sub hj)).mpr
    (sep i hi j hj (fun e => ne (congrArg _ e)))

theorem injective (h : T ∈ packings s R) : Set.InjOn (embed s R) ↑T := by
  obtain ⟨sub,sep⟩ := mem_filter.mp h
  rw [mem_powerset] at sub
  intro i hi j hj eq
  by_contra ne
  have e := (apart_iff R (sub hi) (sub hj)).mpr (sep i hi j hj ne)
  rw [eq] at e
  exact e.notWithin (Rect.Within.refl _)

end ClosedGrid
end Guillotine
