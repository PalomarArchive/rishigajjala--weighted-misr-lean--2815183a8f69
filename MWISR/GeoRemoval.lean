module

public import MWISR.GeoLabels

@[expose] public section

/-!
Each rectangle is removed at its largest passing scale, or at scale one.
Testing in the original family lets us specify every removal independently.
Weighted order statistics give the local depth bound with ties allowed.
-/
noncomputable section
open Classical Finset
namespace MWISR.Geo

variable {s u : Family} {R : Rectangles} {m : Mass} {L : ℕ}

def lower (u : Family) (f : ℕ → ℝ) (i : ℕ) := u.filter fun j => f j ≤ f i

def sparse (u : Family) (f : ℕ → ℝ) (m : Mass) (c : ℕ) :=
  u.filter fun i => (∑ j ∈ lower u f i, m j) < c

theorem sparse_bound (u : Family) (f : ℕ → ℝ) (m : Mass) (c : ℕ) :
    (∑ i ∈ sparse u f m c, m i) ≤ c := by
  by_cases h : (sparse u f m c).Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image _ f h
    refine le_trans (sum_sub m ?_) (mem_filter.mp hi).2.le
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, hmax j hj⟩
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact Nat.zero_le _

namespace Labels
variable (A : Labels s R m L) {i W a : ℕ}

/-- The members of the label cell through p that meet the side at height y.
The side in question belongs to a rectangle containing p. -/
def side (W a : ℕ) (p : Point) (y : ℝ) :=
  s.filter fun k => Cell a W (A.label k) ∧ (R k).Hit p ∧ (R k).Y.Hit y

def Pass (i W : ℕ) (p : Point) : Prop :=
  (R i).Hit p ∧
  4*W ≤ (∑ k ∈ A.side W (start W (A.label i)) p (R i).Y.hi, m k) ∧
  4*W ≤ (∑ k ∈ A.side W (start W (A.label i)) p (R i).Y.lo, m k)

def choices (i : ℕ) := (scales L).filter fun W => W = 1 ∨ ∃ p, A.Pass i W p

theorem choices_ne (i : ℕ) : (A.choices i).Nonempty :=
  ⟨1, mem_filter.mpr ⟨scale_one L, Or.inl rfl⟩⟩

def rem (i : ℕ) := (A.choices i).max' (A.choices_ne i)

theorem rem_mem (i : ℕ) : A.rem i ∈ scales L :=
  (mem_filter.mp (max'_mem _ (A.choices_ne i))).1

theorem rem_ge (hW : W ∈ scales L) {p : Point} (h : A.Pass i W p) : W ≤ A.rem i :=
  le_max' _ _ (mem_filter.mpr ⟨hW, Or.inr ⟨p, h⟩⟩)

theorem mark_exists (i : ℕ) : ∃ p, (R i).Hit p ∧ (1 < A.rem i → A.Pass i (A.rem i) p) := by
  rcases (mem_filter.mp (max'_mem _ (A.choices_ne i))).2 with he | ⟨p,hp⟩
  · change A.rem i = 1 at he
    exact ⟨((R i).X.lo, (R i).Y.lo), ⟨hit_lo _, hit_lo _⟩, fun h => by omega⟩
  · exact ⟨p, hp.1, fun _ => hp⟩

def markPoint (i : ℕ) := Classical.choose (A.mark_exists i)

def mark (i : ℕ) := (A.markPoint i).2

theorem mark_in (i : ℕ) : (R i).Hit (A.markPoint i) :=
  (Classical.choose_spec (A.mark_exists i)).1

theorem mark_pass (he : A.rem i = W) (hW : 1 < W) : A.Pass i W (A.markPoint i) := by
  subst W
  exact (Classical.choose_spec (A.mark_exists i)).2 hW

/-- At the preceding scale 4W, a survivor at W failed one side test at p.
This puts its lower endpoint or its negative upper endpoint among a group
of total mass at most 16W. -/
theorem prev_cell (p : Point) (hW : 4*W ∈ scales L) (ha : 4*W ∣ a)
    (hu : ∀ i ∈ u, i ∈ s ∧ A.rem i ≤ W ∧ (R i).Hit p ∧ Cell a (4*W) (A.label i)) :
    (∑ k ∈ u, m k) ≤ 32*W := by
  let f := fun k => - (R k).Y.hi
  let g := fun k => (R k).Y.lo
  let c := 4*(4*W)
  have hpos := scale_pos hW
  have hsum := Nat.add_le_add (sparse_bound u f m c) (sparse_bound u g m c)
  refine le_trans (sum_cover m ?_) (hsum.trans (by unfold c; omega))
  intro i hi
  obtain ⟨_, hr, hp, hc⟩ := hu i hi
  by_contra hne
  have htop : c ≤ (∑ k ∈ lower u f i, m k) :=
    le_of_not_gt (fun h => hne (Or.inl (mem_filter.mpr ⟨hi, h⟩)))
  have hbot : c ≤ (∑ k ∈ lower u g i, m k) :=
    le_of_not_gt (fun h => hne (Or.inr (mem_filter.mpr ⟨hi, h⟩)))
  have he := cell_unique (start_dvd (4*W) (A.label i)) ha (in_start hpos _) hc
  have hpass : A.Pass i (4*W) p := by
    unfold Pass
    rw [he]
    refine ⟨hp, htop.trans (sum_sub m ?_), hbot.trans (sum_sub m ?_)⟩
    · intro k hk
      obtain ⟨hk, hf⟩ := mem_filter.mp hk
      obtain ⟨hk, _, hp', hc'⟩ := hu k hk
      have hf' : (R i).Y.hi ≤ (R k).Y.hi := neg_le_neg_iff.mp hf
      exact mem_filter.mpr ⟨hk, hc', hp', hp'.2.1.trans hp.2.2, hf'⟩
    · intro k hk
      obtain ⟨hk, hg⟩ := mem_filter.mp hk
      obtain ⟨hk, _, hp', hc'⟩ := hu k hk
      exact mem_filter.mpr ⟨hk, hc', hp', hg, hp.2.1.trans hp'.2.2⟩
  have := A.rem_ge hW hpass
  omega

theorem local_depth (hW : W ∈ scales L) (z : ℕ) (p : Point) :
    (∑ i ∈ s with A.rem i ≤ W ∧ z ≤ A.label i ∧ A.label i ≤ z+2*W ∧ (R i).Hit p,
       m i) ≤ 64*W := by
  have hpos := scale_pos hW
  obtain ⟨k,hk,he⟩ := scale_info hW
  rcases eq_or_lt_of_le hk with heq | hlt
  · have hD := A.depth p
    rw [← heq, ← he] at hD
    refine le_trans (sum_sub m ?_) (hD.trans (by omega))
    intro i hi
    obtain ⟨hi, _, _, _, hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hp⟩
  · have hW' : 4*W ∈ scales L := by
      refine mem_image.mpr ⟨k+1, mem_range.mpr (by omega), ?_⟩
      rw [pow_succ, he, mul_comm]
    refine le_trans (two_cells (l := A.label) (z := z) (c := 32*W) (scale_pos hW') ?_ ?_)
      (by omega)
    · intro i hi
      obtain ⟨_, _, hlo, hhi, _⟩ := mem_filter.mp hi
      exact ⟨hlo, by omega⟩
    · intro a ha
      apply A.prev_cell p hW' ha
      intro i hi
      obtain ⟨hi, hc⟩ := mem_filter.mp hi
      obtain ⟨hi, hr, _, _, hp⟩ := mem_filter.mp hi
      exact ⟨hi, hr, hp, hc⟩

end Labels
end MWISR.Geo
