module

public import WeightBits.Solution

@[expose] public section

/-!
# Coordinates used in the global table

The frame starts at −1. After adding one to every coordinate, all global
grid lines are natural numbers at most 8n+4. The rounded endpoints used
in the local contact graph are signed integers bounded in terms of the
number of anchors.
-/
open Classical Finset CutCount
noncomputable section
namespace GridMW.WeightBits

def Coordinate (n : ℕ) (x : ℝ) := ∃ v : ℕ, v ≤ 8*n+4 ∧ x+1 = v

variable {n : ℕ} {X : Finset ℝ} {s : IDSet} {R : MWISR.Rectangles}

lemma endpoint_count (s : IDSet) (f : ℕ → MWISR.Seg) :
    (endpoints s f).card ≤ 2*s.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma marker_coord (h : X.card ≤ 2*n) (p : ℝ) (m : ℕ) (le : m ≤ 3) :
    Coordinate n (marker X p + m - 1) := by
  have b := (card_filter_le X (fun z => z < p)).trans h
  refine ⟨4 * (X.filter (· < p)).card + 1 + m,by omega,?_⟩
  simp [marker]

lemma lines_coord {f : ℕ → Span} {V : Finset Atom} {z : Atom → ℝ}
    (h : X.card ≤ 2*n) (v : ∀ i, ∃ I, f i = opened X I)
    (p : ∀ u, ∃ x, z u = marker X x) (x : ℝ)
    (m : x ∈ linesOn s (frame X) f V z) : Coordinate n x := by
  rcases mem_insert.mp m with rfl|m
  · exact ⟨0,Nat.zero_le _,by simp [frame]⟩
  rcases mem_insert.mp m with rfl|m
  · refine ⟨4*X.card+4,by omega,?_⟩
    simp only [frame]
    push_cast
    ring
  rcases mem_union.mp m with a|a
  · rcases mem_union.mp a with b|b <;> obtain ⟨i,_,rfl⟩ := mem_image.mp b <;>
      obtain ⟨I,e⟩ := v i <;> rw [e]
    · simpa [opened] using marker_coord h I.lo 0 (by decide)
    · change Coordinate n (marker X I.hi + 1)
      convert marker_coord h I.hi 2 (by decide) using 1
      push_cast
      ring
  · obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨r,e⟩ := p u
    rw [e]
    simpa using marker_coord h r 1 (by decide)

def Coordinates (A : Board) (n : ℕ) :=
  (∀ x ∈ A.gridX, Coordinate n x) ∧ (∀ y ∈ A.gridY, Coordinate n y)

lemma Coordinates.turn {A : Board} (g : Coordinates A n) : Coordinates A.turn n := ⟨g.2,g.1⟩

theorem build_coordinates (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) (a : Scale) : Coordinates (build s R w π a) s.card := by
  constructor
  · intro x m
    exact lines_coord (X := Xends s R) (endpoint_count _ _)
      (fun i => ⟨(R i).X,rfl⟩) (fun u => ⟨(witness s R u).1,rfl⟩) x m
  · intro y m
    exact lines_coord (X := Yends s R) (endpoint_count _ _)
      (fun i => ⟨(R i).Y,rfl⟩) (fun u => ⟨(witness s R u).2,rfl⟩) y m

theorem block_coordinates {t : Inner.Task} (h : t.Valid) (i : ℕ) (axis : Bool) :
    -2 ≤ PackingGrid.left t.plane i axis ∧
    PackingGrid.left t.plane i axis ≤ 4*(t.A.scale.g : ℤ)+1 ∧
    -2 ≤ PackingGrid.right t.plane i axis ∧
    PackingGrid.right t.plane i axis ≤ 4*(t.A.scale.g : ℤ)+1 := by
  have l (x : ℝ) : PackingGrid.before (t.plane.anchor axis) x ≤ t.A.scale.g :=
    (card_filter_le _ _).trans (h.grid axis)
  have lo := l (t.plane.rect i axis).lo
  have hi := l (t.plane.rect i axis).hi
  unfold PackingGrid.left PackingGrid.right PackingGrid.lower PackingGrid.upper
  split_ifs <;> omega

end GridMW.WeightBits
