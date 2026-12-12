module

public import MWISR.GeoBasic

@[expose] public section

/-!
The predecessor count includes containers. A strict vertical span forces
strictly greater height, so labels can be assigned even with ties in height.
-/
noncomputable section
open Classical Finset
namespace MWISR.Geo

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}

def preds (s : Family) (R : Rectangles) (l : ℕ → ℕ) (i : ℕ) (z : ℝ) (b : ℕ) :=
  s.filter fun j => (R j).Y.Spans (R i).Y ∧ (R j).X.Hit z ∧ l j < b

def count (s : Family) (R : Rectangles) (m : Mass) (l : ℕ → ℕ)
    (i : ℕ) (z : ℝ) (b : ℕ) := ∑ j ∈ preds s R l i z b, m j

def atX (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (l : ℕ → ℕ) (i : ℕ) (z : ℝ) := search (count s R m l i z) (2*L) 0

theorem atX_lt (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (l : ℕ → ℕ) (i : ℕ) (z : ℝ) : atX s R m L l i z < 4^L := by
  rw [pow_four]
  simpa [atX] using (search_range (count s R m l i z) (2*L) 0).2

theorem best_x (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (l : ℕ → ℕ) (i : ℕ) :
    ∃ z, (R i).X.Hit z ∧ ∀ y, (R i).X.Hit y →
      atX s R m L l i y ≤ atX s R m L l i z := by
  let f := atX s R m L l i
  let v := (range (4^L)).filter (fun k => ∃ z, (R i).X.Hit z ∧ f z = k)
  have hm (z) (hz : (R i).X.Hit z) : f z ∈ v := by
    exact mem_filter.mpr ⟨mem_range.mpr (atX_lt _ _ _ _ _ _ _), z, hz, rfl⟩
  have hn : v.Nonempty := ⟨_, hm _ (hit_lo _)⟩
  obtain ⟨z, hz, he⟩ := (mem_filter.mp (v.max'_mem hn)).2
  refine ⟨z, hz, fun y hy => ?_⟩
  change f y ≤ f z
  rw [he]
  exact le_max' _ _ (hm y hy)

theorem atX_congr {l l' : ℕ → ℕ} {i : ℕ} {z : ℝ}
    (h : ∀ j, (R j).Y.Spans (R i).Y → l j = l' j) :
    atX s R m L l i z = atX s R m L l' i z := by
  have hc : count s R m l i z = count s R m l' i z := by
    funext b
    unfold count preds
    refine sum_congr (filter_congr ?_) fun _ _ => rfl
    intro j _
    by_cases hj : (R j).Y.Spans (R i).Y
    · rw [h j hj]
    · simp [hj]
  unfold atX
  rw [hc]

def HasLabel (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (l : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) : Prop :=
  (R i).X.Hit (x i) ∧ l i = atX s R m L l i (x i) ∧
    ∀ z, (R i).X.Hit z → atX s R m L l i z ≤ l i

/-- Fill the labels of a finite set by assigning a minimum-height member last.
The predecessor set is always taken in the original family s. -/
theorem assign (s : Family) (R : Rectangles) (m : Mass) (L : ℕ) (t : Family) :
    ∃ l x, ∀ i ∈ t, HasLabel s R m L l x i := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hempty : t.Nonempty
    · obtain ⟨i, hi, hmin⟩ := t.exists_min_image
        (fun k => (R k).Y.hi - (R k).Y.lo) hempty
      obtain ⟨l, x, hx⟩ := ih (t.erase i) (erase_ssubset hi)
      obtain ⟨z, hz, hb⟩ := best_x s R m L l i
      let l' := Function.update l i (atX s R m L l i z)
      let x' := Function.update x i z
      have he (j) (hj : j ∈ t) (y : ℝ) :
          atX s R m L l' j y = atX s R m L l j y := by
        apply atX_congr
        intro k hk
        have hd : k ≠ i := by
          intro e
          subst k
          have hf := hmin j hj
          have hlo := hk.1
          have hhi := hk.2
          linarith
        exact Function.update_of_ne hd _ _
      refine ⟨l', x', fun j hj => ?_⟩
      unfold HasLabel
      simp only [he j hj]
      by_cases e : j = i
      · subst j
        simpa [l', x'] using And.intro hz (And.intro
          (rfl : atX s R m L l i z = atX s R m L l i z) hb)
      · simpa [l', x', e, HasLabel] using hx j (mem_erase.mpr ⟨e, hj⟩)
    · exact ⟨fun _ => 0, fun _ => 0, fun i hi => False.elim (hempty ⟨i, hi⟩)⟩

structure Labels (s : Family) (R : Rectangles) (m : Mass) (L : ℕ) where
  label : ℕ → ℕ
  x : ℕ → ℝ
  spec : ∀ i ∈ s, HasLabel s R m L label x i
  pos : ∀ i ∈ s, 0 < m i
  depth : DepthAtMost s R m (4^L)

namespace Labels
variable (A : Labels s R m L) {i j a W : ℕ} {z : ℝ}

theorem label_lt (hi : i ∈ s) : A.label i < 4^L :=
  (A.spec i hi).2.1.trans_lt (atX_lt _ _ _ _ _ _ _)

theorem test (hi : i ∈ s) (hz : (R i).X.Hit z) (hW : W ∈ scales L)
    (ha : W ∣ a) (hc : Cell a W (atX s R m L A.label i z)) :
    a ≤ count s R m A.label i z a ∧ count s R m A.label i z (a+W) < a+W := by
  have hd : count s R m A.label i z (4^L) < 4^L := by
    let p : Point := (z, (R i).Y.lo)
    have hi' : i ∈ s.filter (fun j => (R j).Hit p) :=
      mem_filter.mpr ⟨hi, hz, hit_lo _⟩
    have ho : i ∉ preds s R A.label i z (4^L) := by
      intro h
      exact (lt_irrefl _) (mem_filter.mp h).2.1.1
    have hsum : m i + count s R m A.label i z (4^L) ≤ 4^L := by
      refine le_trans (sum_extra m hi' ho ?_) (A.depth p)
      intro j hj
      obtain ⟨hj, hs, hx, _⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, hx, hits_of_span hs (hit_lo _)⟩
    have hp := A.pos i hi
    omega
  obtain ⟨k,hk,rfl⟩ := scale_info hW
  rw [pow_four] at hd ha hc ⊢
  unfold atX at hc
  exact search_cell (n := 2*L) (a := 0) (d := count s R m A.label i z)
    (dvd_zero _) (Nat.zero_le _) (by simpa only [zero_add] using hd)
    (by omega : 2*k ≤ 2*L) ha hc

theorem at_witness (hi : i ∈ s) (hW : W ∈ scales L)
    (ha : W ∣ a) (hc : Cell a W (A.label i)) :
    a ≤ count s R m A.label i (A.x i) a ∧
    count s R m A.label i (A.x i) (a+W) < a+W := by
  rw [(A.spec i hi).2.1] at hc
  exact A.test hi (A.spec i hi).1 hW ha hc

theorem preds_sub {l : ℕ → ℕ} (h : (R i).VCross (R j)) {b c : ℕ} (hbc : b ≤ c) :
    ∀ k ∈ preds s R l i z b, k ∈ preds s R l j z c := by
  intro k hk
  obtain ⟨hk, hy, hx, hl⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk, spans_trans hy h.1, hx, hl.trans_le hbc⟩

theorem cross_at (hi : i ∈ s) (hj : j ∈ s) (h : (R i).VCross (R j)) :
    A.label i < atX s R m L A.label j (A.x i) := by
  have hle : A.label i ≤ atX s R m L A.label j (A.x i) := by
    rw [(A.spec i hi).2.1]
    exact search_mono (fun k => sum_sub m (preds_sub h (le_refl k))) _ _
  refine lt_of_le_of_ne hle ?_
  intro he
  have hc : Cell (A.label i) 1 (A.label i) := ⟨le_rfl, Nat.lt_succ_self _⟩
  have hlow := (A.at_witness hi (scale_one L) (one_dvd _) hc).1
  have hx := (A.spec i hi).1
  have hu := (A.test hj (hits_of_span h.2 hx) (scale_one L)
    (one_dvd (A.label i)) (he ▸ hc : Cell (A.label i) 1
      (atX s R m L A.label j (A.x i)))).2
  have hin : i ∈ preds s R A.label j (A.x i) (A.label i + 1) :=
    mem_filter.mpr ⟨hi, h.1, hx, Nat.lt_succ_self _⟩
  have hout : i ∉ preds s R A.label i (A.x i) (A.label i) :=
    fun hm => (lt_irrefl _) (mem_filter.mp hm).2.2.2
  have hsum : m i + count s R m A.label i (A.x i) (A.label i) ≤
      count s R m A.label j (A.x i) (A.label i+1) :=
    sum_extra m hin hout (preds_sub h (Nat.le_succ _))
  have hp := A.pos i hi
  omega

theorem inc (hi : i ∈ s) (hj : j ∈ s) (h : (R i).VCross (R j)) :
    A.label i < A.label j :=
  (A.cross_at hi hj h).trans_le ((A.spec j hj).2.2 _ (hits_of_span h.2 (A.spec i hi).1))

def through (j a W : ℕ) (z : ℝ) : Family :=
  s.filter fun k => (R k).Y.Spans (R j).Y ∧ (R k).X.Hit z ∧ Cell a W (A.label k)

/-- A witness of a proper crossing bounds the total mass of *all* vertical
predecessors through its abscissa, including containers in the same cell. -/
theorem witness_bound (hi : i ∈ s) (hj : j ∈ s) (h : (R i).VCross (R j))
    (hW : W ∈ scales L) (ha : W ∣ a) (hc : Cell a W (A.label i))
    (ht : A.label j < a+2*W) :
    (∑ k ∈ A.through j a W (A.x i), m k) < 2*W := by
  have hx := hits_of_span h.2 (A.spec i hi).1
  have hlow := (A.at_witness hi hW ha hc).1
  let d := count s R m A.label j (A.x i)
  let l := atX s R m L A.label j (A.x i)
  have hb : d (a+W) < a+2*W := by
    have hl : a ≤ l := hc.1.trans (A.cross_at hi hj h).le
    have hu : l < a+2*W := ((A.spec j hj).2.2 _ hx).trans_lt ht
    by_cases hlt : l < a+W
    · exact (A.test hj hx hW ha ⟨hl,hlt⟩).2.trans_le (by omega)
    · have hc' : Cell (a+W) W l := ⟨by omega, by omega⟩
      have hg : d (a+W+W) < a+W+W :=
        (A.test hj hx hW (dvd_add ha (dvd_refl _)) hc').2
      have hd : d (a+W) ≤ d (a+W+W) := by
        refine sum_sub m ?_
        intro k hk
        obtain ⟨hk, hy, hz, hl'⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk, hy, hz, hl'.trans_le (Nat.le_add_right _ _)⟩
      omega
  let u := preds s R A.label i (A.x i) a
  let v := A.through j a W (A.x i)
  have hd : Disjoint u v := by
    apply disjoint_left.mpr
    intro k hku hkv
    exact (not_le.mpr (mem_filter.mp hku).2.2.2) (mem_filter.mp hkv).2.2.2.1
  have hsum : (∑ k ∈ u, m k) + (∑ k ∈ v, m k) ≤ d (a+W) := by
    rw [← sum_union hd]
    refine sum_sub m ?_
    intro k hk
    rcases mem_union.mp hk with hku | hkv
    · exact preds_sub h (Nat.le_add_right _ _) _ hku
    · obtain ⟨hk, hy, hz, hl⟩ := mem_filter.mp hkv
      exact mem_filter.mpr ⟨hk, hy, hz, hl.2⟩
  change a ≤ ∑ k ∈ u, m k at hlow
  change (∑ k ∈ v, m k) < 2*W
  omega

end Labels
end MWISR.Geo
