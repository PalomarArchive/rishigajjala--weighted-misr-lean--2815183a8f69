module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Counting the forced rail hits

Band indices are zero-based. Their equally spaced thresholds can be translated
uniformly without affecting the argument. At scale `j`, `hits j` records the
threshold indices where at least one rail copy is hit at that scale. Thus a
threshold is counted only once even if both associated copies are hit.
-/

namespace AxisParallelGuillotineCuts.Guillotine.Counting

open Finset
open scoped BigOperators

/-- The equal-width block with index `h` in a scale partition. -/
def block (b h : ℕ) : Finset ℕ := Ico (h * b) ((h + 1) * b)

/-- At most `2*T+1` integer-spaced thresholds are within distance `T`
of any real cut coordinate. The translation of the threshold grid is arbitrary. -/
theorem near_threshold_count (S : Finset ℕ) (x shift : ℝ) (T : ℕ) :
    (S.filter (fun (i : ℕ) => |(i : ℝ) + shift - x| ≤ T)).card ≤ 2*T + 1 := by
  classical
  let A := S.filter (fun (i : ℕ) => |(i : ℝ) + shift - x| ≤ T)
  change A.card ≤ _
  by_cases h : A.Nonempty
  · let u := A.min' h
    have hu : u ∈ A := A.min'_mem h
    have huNear := (mem_filter.mp hu).2
    have hsub : A ⊆ Icc u (u + 2*T) := by
      intro i hi
      have hiNear := (mem_filter.mp hi).2
      have huLo := (abs_le.mp huNear).1
      have hiHi := (abs_le.mp hiNear).2
      have hh : (i : ℝ) ≤ (u : ℝ) + 2*(T : ℝ) := by linarith
      exact mem_Icc.mpr ⟨A.min'_le i hi, by exact_mod_cast hh⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Geometric input at one block. Its first mark-separating cut hits a rail
at every threshold in the span of the extreme marks outside the near window. -/
def FirstCutRule (marked hits bands : Finset ℕ) (T : ℕ) (shift : ℝ) : Prop :=
  2 ≤ (marked ∩ bands).card →
  ∃ (u v : ℕ) (x : ℝ), u ≤ v ∧
    (marked ∩ bands) ⊆ Icc u v ∧ Ico u v ⊆ bands ∧
    ∀ i ∈ Ico u v, (T : ℝ) < |(i : ℝ) + shift - x| → i ∈ hits

/-- The extrema of the marked bands and their first separating cut. A signed
distance between the two shell radii certifies the corresponding physical box.
The upper radius here is the block width, which lies within the paper's shell. -/
def MarkSplit (marked upper lower : Finset ℕ) (b h T : ℕ) : Prop :=
  ∀ hn : (marked ∩ block b h).Nonempty, 2 ≤ (marked ∩ block b h).card →
    let u := (marked ∩ block b h).min' hn
    let v := (marked ∩ block b h).max' hn
    ∃ x : ℝ, (u : ℝ) - 1/10 < x ∧ x < (v : ℝ) + 1/10 ∧
      ∀ i ∈ Ico u v,
        let a : ℝ := (i : ℝ) + 1/2
        ((T : ℝ) < x-a → x-a < b → i ∈ upper) ∧
        ((T : ℝ) < a-x → a-x < b → i ∈ lower)

/-- A first split between the extreme marked positions sees the whole threshold
span within one block width, so the two directional certificates suffice. -/
theorem firstCutRule_of_markSplit (marked upper lower : Finset ℕ) (b h T : ℕ)
    (hsplit : MarkSplit marked upper lower b h T) :
    FirstCutRule marked (upper ∪ lower) (block b h) T (1/2) := by
  classical
  intro htwo
  let A := marked ∩ block b h
  have hn : A.Nonempty := card_pos.mp (by change 0 < (marked ∩ block b h).card; omega)
  let u := A.min' hn
  let v := A.max' hn
  have hu : u ∈ A := A.min'_mem hn
  have hv : v ∈ A := A.max'_mem hn
  have uLo := (mem_Ico.mp (mem_inter.mp hu).2).1
  have vHi := (mem_Ico.mp (mem_inter.mp hv).2).2
  change h*b ≤ u at uLo
  change v < (h+1)*b at vHi
  rw [Nat.add_mul, Nat.one_mul] at vHi
  obtain ⟨x, hxlo, hxhi, hhit⟩ := hsplit hn htwo
  change (u : ℝ) - 1/10 < x at hxlo
  change x < (v : ℝ) + 1/10 at hxhi
  refine ⟨u, v, x, A.min'_le _ hv, ?_, ?_, ?_⟩
  · intro i hi
    exact mem_Icc.mpr ⟨A.min'_le _ hi, A.le_max' _ hi⟩
  · intro i hi
    obtain ⟨hui, hiv⟩ := mem_Ico.mp hi
    apply mem_Ico.mpr
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro i hi hfar
    obtain ⟨hui, hiv⟩ := mem_Ico.mp hi
    have hvub : v+1 ≤ u+b := by omega
    have hbR : (v : ℝ)+1 ≤ (u : ℝ)+b := by exact_mod_cast hvub
    have huR : (u : ℝ) ≤ i := by exact_mod_cast hui
    have hiR : (i : ℝ)+1 ≤ v := by exact_mod_cast (Nat.succ_le_of_lt hiv)
    have hright : x-((i : ℝ)+1/2) < b := by linarith
    have hleft : (i : ℝ)+1/2-x < b := by linarith
    obtain ⟨hup, hlow⟩ := hhit i hi
    rcases lt_abs.mp hfar with hl | hr
    · exact mem_union_right _ (hlow hl hleft)
    · exact mem_union_left _ (hup (by linarith) hright)

theorem block_density (marked hits bands : Finset ℕ) (T : ℕ) (shift : ℝ)
    (rule : FirstCutRule marked hits bands T shift) :
    (marked ∩ bands).card ≤ (hits ∩ bands).card + (2*T+2) := by
  classical
  by_cases h : 2 ≤ (marked ∩ bands).card
  · obtain ⟨u, v, x, huv, hm, hb, hf⟩ := rule h
    let near := (Ico u v).filter (fun (i : ℕ) => |(i : ℝ) + shift - x| ≤ T)
    have hnear : near.card ≤ 2*T+1 := near_threshold_count _ _ _ _
    have hcover : Ico u v ⊆ (hits ∩ bands) ∪ near := by
      intro i hi
      by_cases hn : |(i : ℝ) + shift - x| ≤ T
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, hn⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hf i hi (lt_of_not_ge hn), hb hi⟩)
    have ha := (card_le_card hcover).trans (card_union_le _ _)
    have hm' := card_le_card hm
    rw [Nat.card_Icc] at hm'
    rw [Nat.card_Ico] at ha
    omega
  · omega

/-- Adjacent blocks partition the zero-based band indices without duplication. -/
theorem sum_block_cards (A : Finset ℕ) (b m : ℕ) :
    ∑ h ∈ range m, (A ∩ block b h).card = (A ∩ range (m*b)).card := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hu : A ∩ range (m*b) ∪ (A ∩ block b m) = A ∩ range ((m+1)*b) := by
      ext i
      simp only [mem_union, mem_inter, mem_range, block, mem_Ico]
      simp only [Nat.add_mul, Nat.one_mul]
      by_cases hA : i ∈ A
      · simp only [hA, true_and]
        omega
      · simp [hA]
    have hd : Disjoint (A ∩ range (m*b)) (A ∩ block b m) := by
      refine Finset.disjoint_left.mpr ?_
      intro i h₁ h₂
      have hlt := mem_range.mp (mem_inter.mp h₁).2
      have hge := (mem_Ico.mp (mem_inter.mp h₂).2).1
      omega
    rw [← card_union_of_disjoint hd, hu]

/-- The exact block arithmetic for `N = C^k`, `T = C^j` and even `C`.
The last bound is the per-scale loss budget `8*N/C`. -/
theorem scale_sizes {C k j : ℕ} (evenC : Even C) (hC : 2 ≤ C) (hj : j < k) :
    let T := C^j
    let m := 2*C^(k-1-j)
    let b := C/2*T
    m*b = C^k ∧ m*(2*T+2) ≤ 8*C^(k-1) := by
  dsimp only
  have he : k - 1 - j + j = k - 1 := by omega
  have hk : (k-1) + 1 = k := by omega
  have hc : 2 * (C / 2) = C := by obtain ⟨c, hc⟩ := evenC; omega
  have ht : 1 ≤ C^j := Nat.one_le_pow _ _ (by omega)
  constructor
  · calc 2 * C^(k-1-j) * (C / 2 * C^j)
          = (2*(C/2)) * (C^(k-1-j)*C^j) := by ring
       _ = C*C^(k-1) := by rw [hc, ← pow_add, he]
       _ = C^((k-1)+1) := by rw [pow_succ]; ac_rfl
       _ = C^k := by rw [hk]
  · calc 2*C^(k-1-j)*(2*C^j+2)
          ≤ 2*C^(k-1-j)*(4*C^j) := Nat.mul_le_mul_left _ (by omega)
       _ = 8*(C^(k-1-j)*C^j) := by ring
       _ = 8*C^(k-1) := by rw [← pow_add, he]

/-- Across all scales, the number of distinct scale/threshold certificates is
at least `k*s - 8*k*C^(k-1)`, where `s` is the number of marked bands. -/
theorem multiscale_density (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C)
    (marked : Finset ℕ) (hits : ℕ → Finset ℕ) (shift : ℝ)
    (rule : ∀ j < k, ∀ h < 2*C^(k-1-j),
      FirstCutRule marked (hits j) (block (C/2*C^j) h) (C^j) shift) :
    k*(marked ∩ range (C^k)).card ≤
      (∑ j ∈ range k, (hits j ∩ range (C^k)).card) + k*(8*C^(k-1)) := by
  classical
  have hscale (j : ℕ) (hj : j ∈ range k) :
      (marked ∩ range (C^k)).card ≤ (hits j ∩ range (C^k)).card + 8*C^(k-1) := by
    let m := 2*C^(k-1-j)
    let b := C/2*C^j
    obtain ⟨hs, he⟩ := scale_sizes evenC hC (mem_range.mp hj)
    have hsum := Finset.sum_le_sum (s := range m) (fun h hh =>
      block_density marked (hits j) (block b h) (C^j) shift
        (rule j (mem_range.mp hj) h (mem_range.mp hh)))
    rw [sum_add_distrib, sum_block_cards, sum_block_cards] at hsum
    simp only [sum_const, card_range, Nat.nsmul_eq_mul] at hsum
    change m*b = C^k at hs
    change m*(2*C^j+2) ≤ 8*C^(k-1) at he
    rw [hs] at hsum
    omega
  have hsum := Finset.sum_le_sum (s := range k) hscale
  simpa only [sum_const, sum_add_distrib, card_range, Nat.nsmul_eq_mul] using hsum

/-- Paper Lemma 3's finite density estimate with a separate identity for each
upper and lower box. Every mark lies in the represented band range; `split`
supplies the first-cut coordinate and its geometric shell incidences. -/
theorem forced_hits (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C)
    (marked : Finset ℕ) (upper lower : ℕ → Finset ℕ)
    (inside : marked ⊆ range (C^k))
    (split : ∀ j < k, ∀ h < 2*C^(k-1-j),
      MarkSplit marked (upper j) (lower j) (C/2*C^j) h (C^j)) :
    k * marked.card ≤
      (∑ j ∈ range k, ((upper j ∩ range (C^k)).card +
                        (lower j ∩ range (C^k)).card)) + k*(8*C^(k-1)) := by
  classical
  have h := multiscale_density C k evenC hC marked (fun j => upper j ∪ lower j) (1/2)
    (fun j hj h hh => firstCutRule_of_markSplit _ _ _ _ _ _ (split j hj h hh))
  rw [inter_eq_left.mpr inside] at h
  apply h.trans
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro j _
  rw [union_inter_distrib_right]
  exact card_union_le _ _

end AxisParallelGuillotineCuts.Guillotine.Counting
