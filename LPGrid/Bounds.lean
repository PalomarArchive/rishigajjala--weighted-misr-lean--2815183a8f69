module

public import LPGrid.Marks

@[expose] public section

/-!
# Size of the endpoint computations

Each label row tests at most n columns. A binary search has 2L levels
and every predecessor test scans at most n indices. A removal row tests
at most (L+1)n² scale-point pairs, with two side sums per pair.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPGrid
open Geo

variable {s : Family} {R : Rectangles} {m : Mass} {N L W : ℕ}

/-- Even the ambient depth hypothesis can be tested on the endpoint grid. -/
theorem depth_iff :
    DepthAtMost s R m N ↔ ∀ p ∈ grid s R, (∑ i ∈ s with (R i).Hit p, m i) ≤ N := by
  refine ⟨fun h p _ => h p,?_⟩
  intro h p
  by_cases nonempty : (s.filter fun i => (R i).Hit p).Nonempty
  · obtain ⟨i,hi⟩ := nonempty
    obtain ⟨q,hq,keep⟩ := grid_shift (mem_filter.mp hi).1 (mem_filter.mp hi).2
    apply le_trans _ (h q hq)
    apply Geo.sum_sub
    intro j hj
    obtain ⟨js,hit⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨js,keep j js hit⟩
  rw [not_nonempty_iff_eq_empty.mp nonempty,sum_empty]
  exact Nat.zero_le _

theorem label_searches (s : Family) (R : Rectangles) :
    (∑ i ∈ s, (columns s R i).card) ≤ s.card^2 := by
  rw [pow_two]
  exact sum_le_card_nsmul _ _ _ (fun i _ => columns_card s R i)

theorem midpoint_budget (s : Family) (R : Rectangles) (L : ℕ) :
    (2*L) * (∑ i ∈ s, (columns s R i).card) ≤ (2*L) * s.card^2 :=
  Nat.mul_le_mul_left _ (label_searches _ _)

theorem removal_tests (s : Family) (R : Rectangles) (L : ℕ) :
    (s ×ˢ (scales L ×ˢ grid s R)).card ≤ (L+1) * s.card^3 := by
  rw [card_product]
  apply (Nat.mul_le_mul_left _ (trial_count s R L)).trans
  exact le_of_eq (by ring)

theorem scale_bound (hW : W ∈ scales L) : W ≤ 4^L := by
  obtain ⟨k,hk,rfl⟩ := scale_info hW
  exact Nat.pow_le_pow_right (by decide) hk

theorem predecessor_bound (hd : DepthAtMost s R m N) (l : ℕ → ℕ)
    (i : ℕ) (x : ℝ) (b : ℕ) :
    (preds s R l i x b).card ≤ s.card ∧ count s R m l i x b ≤ N := by
  refine ⟨card_filter_le _ _,le_trans (Geo.sum_sub m ?_) (hd (x,(R i).Y.lo))⟩
  intro k hk
  obtain ⟨ks,span,hx,_⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨ks,hx,hits_of_span span (hit_lo _)⟩

theorem side_bound (A : Labels s R m L) (W a : ℕ) (p : Point) (y : ℝ) :
    (A.side W a p y).card ≤ s.card ∧ (∑ k ∈ A.side W a p y, m k) ≤ 4^L := by
  refine ⟨card_filter_le _ _,le_trans (Geo.sum_sub m ?_) (A.depth p)⟩
  intro k hk
  obtain ⟨ks,_,hit,_⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨ks,hit⟩

end MWISR.LPGrid
