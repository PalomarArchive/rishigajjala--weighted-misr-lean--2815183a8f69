module

public import Guillotine.LineObstruction

@[expose] public section

/-! A separate pair of search paths for each of the three overlap classes. -/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical

namespace Line

theorem part_plan {k : ℕ} {B C : Finset Rect} (v : Local B C) (small : B.card ≤ k)
    (t : ℝ) (stars : AtMostOne B (crossed C t) ∨ AtMostOne (crossed C t) B) :
    ∃ X Y : Cuts, Plan B C X Y ∧ ∀ q ∈ C, (X q).card ≤ 4*hgt k ∧ (Y q).card ≤ 2 ∧
      (q.y.Hit t → X q = ∅ ∧ Y q = ∅) := by
  obtain ⟨V⟩ := view_exists v t stars
  obtain ⟨U,hU⟩ := search_exists V.edges
  obtain ⟨Z,hZ⟩ := search_exists (sides B)
  refine ⟨_,_,V.valid_plan v hU hZ,?_⟩
  have u : ∀ x, (U x).card ≤ hgt k :=
    fun x => (hU.bound x).trans (Nat.size_le_size
      (V.edge_count.trans (Nat.mul_le_mul_left 2 small)))
  have z : ∀ x, (Z x).card ≤ hgt k :=
    fun x => (hZ.bound x).trans (Nat.size_le_size
      ((sides_bound B).trans (Nat.mul_le_mul_left 2 small)))
  have sum : ∀ x, (both U Z x).card ≤ hgt k + hgt k :=
    fun x => (card_union_le _ _).trans (Nat.add_le_add (u x) (z x))
  intro q hq
  refine ⟨(mask_count sum q).trans (by omega),mask_count V.level_count q,?_⟩
  intro hit
  have p : q ∈ crossed C t := mem_filter.mpr ⟨hq,hit⟩
  simp only [mask,ite_eq_left p,true_and]

end Line

end Guillotine
