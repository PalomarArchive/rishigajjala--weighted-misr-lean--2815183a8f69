module

public import MWISR.GeoCrossings

@[expose] public section

/-!
The geometric certificate. No generic position assumptions are used.
-/
noncomputable section
open Classical Finset
namespace MWISR
namespace Geo.Labels

variable {s u : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable (A : Labels s R m L) {j W a : ℕ}

/-- Within one cell all contributing rectangles pass through one of two
points. Both points use the target's lower ordinate. -/
theorem base_cell (hW : W ∈ scales L) (hw : 1 < W) (hj : j ∈ s) (ha : W ∣ a)
    (hu : ∀ i ∈ u, i ∈ A.crossings j a W ∧ A.rem i = W ∧
      A.label j < A.label i + W ∧ ¬ (R j).Y.Hit (A.mark i)) :
    (∑ i ∈ u, m i) ≤ 128*W := by
  by_cases he : u.Nonempty
  · obtain ⟨t, ht⟩ := he
    obtain ⟨ht', _, hgap, _⟩ := hu t ht
    have hne : (A.crossings j a W).Nonempty := ⟨t,ht'⟩
    have hlt : A.label j < a+2*W := by
      have := (mem_filter.mp ht').2.2.2
      omega
    obtain ⟨b, hb, hlo⟩ := exists_min_image _ A.x hne
    obtain ⟨c, hc, hhi⟩ := exists_max_image _ A.x hne
    have hsum := Nat.add_le_add (A.local_depth hW a (A.x b, (R j).Y.lo))
      (A.local_depth hW a (A.x c, (R j).Y.lo))
    refine le_trans (sum_cover m ?_) (hsum.trans (by omega))
    intro i hi
    obtain ⟨hi', hr, _, hn⟩ := hu i hi
    have hx := A.reaches_extreme hj hW hw ha hlt hb hc hi'
      (hlo i hi') (hhi i hi') hr hn
    obtain ⟨his, hcross, hl, hh⟩ := mem_filter.mp hi'
    have hy := hits_of_span hcross.1 (hit_lo _)
    have hupper : A.label i ≤ a+2*W := by omega
    rcases hx with hx | hx
    · exact Or.inl (mem_filter.mpr ⟨his, hr.le, hl, hupper, hx, hy⟩)
    · exact Or.inr (mem_filter.mpr ⟨his, hr.le, hl, hupper, hx, hy⟩)
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    exact Nat.zero_le _

theorem base_bound (hW : W ∈ scales L) (hj : j ∈ s) :
    (∑ i ∈ s with A.rem i = W ∧ (R i).VCross (R j) ∧
      A.label i < A.label j ∧ A.label j < A.label i + W ∧ ¬ (R j).Y.Hit (A.mark i),
      m i) ≤ 256*W := by
  have hw := scale_pos hW
  refine le_trans (two_cells (l := A.label) (z := A.label j - W)
    (c := 128*W) hw ?_ ?_) (by omega)
  · intro i hi
    obtain ⟨_, _, _, hlo, hhi, _⟩ := mem_filter.mp hi
    exact ⟨by omega, by omega⟩
  · intro a ha
    by_cases h : 1 < W
    · apply A.base_cell hW h hj ha
      intro i hi
      obtain ⟨hi, hcell⟩ := mem_filter.mp hi
      obtain ⟨his, hr, hc, _, hg, hn⟩ := mem_filter.mp hi
      exact ⟨mem_filter.mpr ⟨his, hc, hcell⟩, hr, hg, hn⟩
    · apply le_trans _ (Nat.zero_le _)
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      obtain ⟨_, _, _, hlo, hhi, _⟩ := mem_filter.mp (mem_filter.mp hi).1
      omega

end Geo.Labels

theorem geometry (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hD : DepthAtMost s R m (4^L)) :
    Nonempty (GeoCert s R m L) := by
  obtain ⟨l, x, hx⟩ := Geo.assign s R m L s
  let A : Geo.Labels s R m L := ⟨l, x, hx, hm, hD⟩
  exact ⟨{
    label := A.label
    removal := A.rem
    mark := A.mark
    label_lt := fun _ hi => A.label_lt hi
    removal_mem := fun i _ => A.rem_mem i
    mark_hit := fun i _ => (A.mark_in i).2
    inc := fun _ hi _ hj => A.inc hi hj
    depth := fun _ hW => A.local_depth hW
    base := fun _ hW _ hj _ => A.base_bound hW hj
  }⟩

end MWISR
