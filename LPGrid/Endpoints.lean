module

public import MWISR.GeoRemoval

@[expose] public section

/-!
# Finite endpoint grids

Move a coordinate to the largest start of a closed interval that contained
it. This preserves all incidences at that coordinate, including ties.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPGrid
open Geo

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
  {A : Labels s R m L} {i W : ℕ} {p : Point} {x : ℝ}

def starts (s : Family) (I : ℕ → Seg) : Finset ℝ := s.image fun j => (I j).lo

def columns (s : Family) (R : Rectangles) (i : ℕ) :=
  (starts s (fun j => (R j).X)).filter (R i).X.Hit

def grid (s : Family) (R : Rectangles) : Finset Point :=
  starts s (fun j => (R j).X) ×ˢ starts s (fun j => (R j).Y)

theorem columns_card (s : Family) (R : Rectangles) (i : ℕ) :
    (columns s R i).card ≤ s.card :=
  (card_filter_le _ _).trans card_image_le

theorem grid_card (s : Family) (R : Rectangles) : (grid s R).card ≤ s.card^2 := by
  rw [grid,card_product,pow_two]
  exact Nat.mul_le_mul card_image_le card_image_le

theorem shift {I : ℕ → Seg} (hi : i ∈ s) (h : (I i).Hit x) :
    ∃ y ∈ starts s I, ∀ j ∈ s, (I j).Hit x → (I j).Hit y := by
  have nonempty : (s.filter fun j => (I j).Hit x).Nonempty := ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨k,hk,max⟩ := exists_max_image _ (fun j => (I j).lo) nonempty
  obtain ⟨ks,hx⟩ := mem_filter.mp hk
  exact ⟨(I k).lo,mem_image_of_mem (fun j => (I j).lo) ks,fun j hj h =>
    ⟨max j (mem_filter.mpr ⟨hj,h⟩),hx.1.trans h.2⟩⟩

theorem grid_shift (hi : i ∈ s) (h : (R i).Hit p) :
    ∃ q ∈ grid s R, ∀ j ∈ s, (R j).Hit p → (R j).Hit q := by
  obtain ⟨x,hx,keepX⟩ := shift (I := fun j => (R j).X) hi h.1
  obtain ⟨y,hy,keepY⟩ := shift (I := fun j => (R j).Y) hi h.2
  exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,fun j hj e => ⟨keepX j hj e.1,keepY j hj e.2⟩⟩

theorem shift_label (m : Mass) (L : ℕ) (l : ℕ → ℕ) (hi : i ∈ s) (h : (R i).X.Hit x) :
    ∃ y ∈ columns s R i, atX s R m L l i x ≤ atX s R m L l i y := by
  obtain ⟨y,hy,keep⟩ := shift (I := fun j => (R j).X) hi h
  refine ⟨y,mem_filter.mpr ⟨hy,keep i hi h⟩,search_mono ?_ _ _⟩
  intro b
  apply Geo.sum_sub
  intro j hj
  obtain ⟨js,span,hx,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨js,span,keep j js hx,e⟩

theorem shift_pass (hi : i ∈ s) (h : A.Pass i W p) : ∃ q ∈ grid s R, A.Pass i W q := by
  obtain ⟨q,hq,keep⟩ := grid_shift hi h.1
  have inc (a : ℕ) (y : ℝ) :
      (∑ k ∈ A.side W a p y, m k) ≤ ∑ k ∈ A.side W a q y, m k := by
    apply Geo.sum_sub
    intro k hk
    obtain ⟨ks,cell,hp,hy⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨ks,cell,keep k ks hp,hy⟩
  exact ⟨q,hq,keep i hi h.1,h.2.1.trans (inc _ _),h.2.2.trans (inc _ _)⟩

/-- One finite maximization operation, used for both tables. -/
def top {α : Type} (f : α → ℕ) (default : α) (v : Finset α) : α :=
  if h : v.Nonempty then (exists_max_image v f h).choose else default

theorem top_spec {α : Type} (f : α → ℕ) (default : α) {v : Finset α} (h : v.Nonempty) :
    top f default v ∈ v ∧ ∀ y ∈ v, f y ≤ f (top f default v) := by
  rw [top,dite_eq_left h]
  exact (exists_max_image v f h).choose_spec

end MWISR.LPGrid
