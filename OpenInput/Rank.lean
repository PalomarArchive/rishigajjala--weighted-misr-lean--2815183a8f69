module

public import RectangleModel
public import Markers.Rank

@[expose] public section

/-!
# Closed integer input from endpoint comparisons

Markers are four times the rank among distinct endpoints plus one.
An open interval moves both endpoints inward by one marker unit. A
closed interval moves them outward by one unit. All arithmetic in these
two transformations is on ranks. The real coordinates are only compared.
-/
open Classical Finset
noncomputable section
namespace MWISR.OpenInput
set_option autoImplicit false

variable {s : Family} {R : Rectangles} {f : ℕ → Seg} {i j : ℕ}
variable {X : Finset ℝ} {x y : ℝ} {I J : Seg}

open GridMW (endpoints Xends Yends marker mark_sep mark_mono)

def origin : Box := ⟨⟨0,0,le_rfl⟩,⟨0,0,le_rfl⟩⟩

def shrink (X : Finset ℝ) (I : Seg) : Seg :=
  if h : I.lo ∈ X ∧ I.lo < I.hi then
    ⟨marker X I.lo + 1, marker X I.hi - 1, by linarith [mark_sep h.1 h.2]⟩
  else ⟨0,0,le_rfl⟩

def widen (X : Finset ℝ) (I : Seg) : Seg :=
  ⟨marker X I.lo - 1, marker X I.hi + 1, by linarith [mark_mono X I.good]⟩

/-- Interior conflicts reduced to closed integer conflicts. -/
def shrunk (s : Family) (R : Rectangles) : Rectangles := fun i =>
  if i ∈ s then
    ⟨shrink (Xends s R) (R i).X,shrink (Yends s R) (R i).Y⟩
  else origin

/-- Closed conflicts reduced to closed integer conflicts, including degeneracies. -/
def widened (s : Family) (R : Rectangles) : Rectangles := fun i =>
  if i ∈ s then
    ⟨widen (Xends s R) (R i).X,widen (Yends s R) (R i).Y⟩
  else origin

theorem start_mem (f : ℕ → Seg) (hi : i ∈ s) : (f i).lo ∈ endpoints s f :=
  mem_union_left _ (mem_image_of_mem _ hi)

theorem end_mem (f : ℕ → Seg) (hi : i ∈ s) : (f i).hi ∈ endpoints s f :=
  mem_union_right _ (mem_image_of_mem _ hi)

theorem endpoints_card (s : Family) (f : ℕ → Seg) : (endpoints s f).card ≤ 2*s.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- Every output coordinate is a natural number in `[0, 8n+2]`. -/
def SmallCoord (n : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, k ≤ 8*n+2 ∧ x = k

def SmallSeg (n : ℕ) (I : Seg) : Prop := SmallCoord n I.lo ∧ SmallCoord n I.hi

def Small (n : ℕ) (B : Box) : Prop := SmallSeg n B.X ∧ SmallSeg n B.Y

theorem marker_small {n : ℕ} (h : X.card ≤ 2*n) (x : ℝ) :
    SmallCoord n (marker X x - 1) ∧ SmallCoord n (marker X x + 1) := by
  have e := (card_filter_le X (fun z => z < x)).trans h
  constructor
  · refine ⟨4*(X.filter (· < x)).card,by omega,?_⟩
    simp [marker]
  · refine ⟨4*(X.filter (· < x)).card+2,by omega,?_⟩
    unfold marker
    push_cast
    ring

theorem zero_small (n : ℕ) : SmallCoord n 0 := ⟨0,Nat.zero_le _,by simp⟩

theorem origin_small (n : ℕ) : Small n origin :=
  ⟨⟨zero_small n,zero_small n⟩,zero_small n,zero_small n⟩

theorem shrink_small {n : ℕ} (h : X.card ≤ 2*n) (I : Seg) :
    SmallSeg n (shrink X I) := by
  unfold shrink
  split
  · exact ⟨(marker_small h _).2,(marker_small h _).1⟩
  · exact ⟨zero_small _,zero_small _⟩

theorem widen_small {n : ℕ} (h : X.card ≤ 2*n) (I : Seg) :
    SmallSeg n (widen X I) :=
  ⟨(marker_small h _).1,(marker_small h _).2⟩

theorem shrunk_small (s : Family) (R : Rectangles) (i : ℕ) :
    Small s.card (shrunk s R i) := by
  unfold shrunk
  split
  · exact ⟨shrink_small (endpoints_card _ _) _, shrink_small (endpoints_card _ _) _⟩
  · exact origin_small _

theorem widened_small (s : Family) (R : Rectangles) (i : ℕ) :
    Small s.card (widened s R i) := by
  unfold widened
  split
  · exact ⟨widen_small (endpoints_card _ _) _, widen_small (endpoints_card _ _) _⟩
  · exact origin_small _

end MWISR.OpenInput
