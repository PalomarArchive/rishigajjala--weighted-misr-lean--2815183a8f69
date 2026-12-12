module

public import MWISR.Base

@[expose] public section

/-!
The objective gain − loss is affine separately in each indicator. Fixing
one coordinate at a time gives a set with at least the fractional score.
Removing the less profitable endpoint of each conflict costs at most loss.
-/

noncomputable section
open Classical Finset
namespace MWISR.Extraction

def setCoord (z : Values) (i : ℕ) (t : ℝ) : Values :=
  fun j => if j = i then t else z j

def score (s : Family) (R : Rectangles) (c z : Values) : ℝ :=
  gain s c z - loss s R c z

private lemma score_affine (s : Family) (R : Rectangles) (c z : Values) (i : ℕ) :
    score s R c z =
      (1 - z i) * score s R c (setCoord z i 0) + z i * score s R c (setCoord z i 1) := by
  have g : gain s c z =
      (1 - z i) * gain s c (setCoord z i 0) + z i * gain s c (setCoord z i 1) := by
    unfold gain
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    by_cases hj : j = i <;> simp [setCoord, hj] <;> ring
  have l : loss s R c z =
      (1 - z i) * loss s R c (setCoord z i 0) + z i * loss s R c (setCoord z i 1) := by
    unfold loss
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro e he
    have hn : e.1 ≠ e.2 := (mem_filter.mp he).2.1.ne
    by_cases a : e.1 = i
    · have b : e.2 ≠ i := fun eq => hn (a.trans eq.symm)
      simp [setCoord, a, b]
      ring
    · by_cases b : e.2 = i <;> simp [setCoord, a, b] <;> ring
  unfold score
  rw [g, l]
  ring

/-- Fix one coordinate, comparing just two scores. -/
def endpoint (s : Family) (R : Rectangles) (c z : Values) (i : ℕ) : ℝ :=
  if score s R c (setCoord z i 0) ≤ score s R c (setCoord z i 1) then 1 else 0

private lemma round_one (s : Family) (R : Rectangles) (c z : Values) (i : ℕ)
    (hi : 0 ≤ z i ∧ z i ≤ 1) :
    let t := endpoint s R c z i
    (t = 0 ∨ t = 1) ∧ score s R c z ≤ score s R c (setCoord z i t) := by
  have he := score_affine s R c z i
  unfold endpoint
  split
  next h =>
    exact ⟨Or.inr rfl, by
      linarith only [he, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi.2)]⟩
  next h =>
    exact ⟨Or.inl rfl, by
      linarith only [he, mul_le_mul_of_nonneg_left (le_of_not_ge h) hi.1]⟩

/-- The list is processed from right to left. -/
def fixList (s : Family) (R : Rectangles) (c z : Values) : List ℕ → Values
  | [] => z
  | i :: u =>
    let y := fixList s R c z u
    setCoord y i (endpoint s R c y i)

private lemma round_all (s : Family) (R : Rectangles) (c z : Values)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) (u : List ℕ) (hu : ∀ i ∈ u, i ∈ s) :
    let y := fixList s R c z u
    (∀ i ∈ u, y i = 0 ∨ y i = 1) ∧
      (∀ i ∉ u, y i = z i) ∧ score s R c z ≤ score s R c y := by
  induction u with
  | nil => exact ⟨by simp, by simp [fixList], le_rfl⟩
  | cons i u ih =>
    let y := fixList s R c z u
    obtain ⟨hy,hsame,hscore⟩ := ih (fun j m => hu j (List.mem_cons_of_mem _ m))
    have hiy : 0 ≤ y i ∧ y i ≤ 1 := by
      by_cases m : i ∈ u
      · rcases hy i m with e|e <;> simp [y,e]
      · have e : y i = z i := hsame i m
        rw [e]
        exact hz i (hu i (List.mem_cons_self ..))
    obtain ⟨ht,hs⟩ := round_one s R c y i hiy
    rw [fixList]
    refine ⟨?_, ?_, hscore.trans hs⟩
    · intro j hj
      by_cases e : j = i
      · simpa [setCoord,e,y] using ht
      · simpa [setCoord,e] using hy j ((List.mem_cons.mp hj).resolve_left e)
    · intro j hj
      simp only [List.mem_cons, not_or] at hj
      simpa [setCoord, hj.1] using hsame j hj.2

def cheaper (c : Values) (e : ℕ × ℕ) : ℕ :=
  if c e.1 ≤ c e.2 then e.1 else e.2

private lemma cheaper_profit (c : Values) (e : ℕ × ℕ) :
    c (cheaper c e) = min (c e.1) (c e.2) := by
  unfold cheaper
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

/-- Round in an input order, then discard cheaper endpoints. -/
def produce (s : Family) (R : Rectangles) (c z : Values) : Family :=
  let y := fixList s R c z s.toList
  let t := s.filter (fun i => y i = 1)
  let E := (edges s R).filter (fun e => y e.1 = 1 ∧ y e.2 = 1)
  t \ E.image (cheaper c)

theorem produce_ok (s : Family) (R : Rectangles) (c z : Values)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) :
    let u := produce s R c z
    u ⊆ s ∧
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬(R i).Meets (R j)) ∧
      gain s c z - loss s R c z ≤ ∑ i ∈ u, c i := by
  let y := fixList s R c z s.toList
  obtain ⟨h, _, hs⟩ := round_all s R c z hz s.toList (fun _ m => mem_toList.mp m)
  have hy (i) (hi : i ∈ s) : y i = 0 ∨ y i = 1 := h i (mem_toList.mpr hi)
  let t := s.filter (fun i => y i = 1)
  let E := (edges s R).filter (fun e => y e.1 = 1 ∧ y e.2 = 1)
  let d := E.image (cheaper c)
  have ht : t ⊆ s := filter_subset _ _
  have hd : d ⊆ t := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨he', h1, h2⟩ := mem_filter.mp he
    have hmem := mem_product.mp (mem_filter.mp he').1
    unfold cheaper
    split
    · exact mem_filter.mpr ⟨hmem.1, h1⟩
    · exact mem_filter.mpr ⟨hmem.2, h2⟩
  have hg : gain s c y = ∑ i ∈ t, c i := by
    unfold gain t
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro i hi
    rcases hy i hi with hi' | hi' <;> simp [hi']
  have hl : loss s R c y = ∑ e ∈ E, c (cheaper c e) := by
    unfold loss E
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro e he
    have hmem := mem_product.mp (mem_filter.mp he).1
    rcases hy _ hmem.1 with h1 | h1 <;>
      rcases hy _ hmem.2 with h2 | h2 <;> simp [h1, h2, cheaper_profit]
  -- Several conflicts can nominate the same endpoint. The image counts it once.
  have hd' : ∑ i ∈ d, c i ≤ loss s R c y := by
    rw [hl]
    exact sum_image_le_of_nonneg (fun i hi => hc i (ht (hd hi)))
  have ho : ∀ i ∈ t \ d, ∀ j ∈ t \ d, i < j → ¬(R i).Meets (R j) := by
    intro i hi j hj hij hm
    obtain ⟨hit, hid⟩ := mem_sdiff.mp hi
    obtain ⟨hjt, hjd⟩ := mem_sdiff.mp hj
    have he : (i, j) ∈ E := by
      refine mem_filter.mpr ⟨?_, (mem_filter.mp hit).2, (mem_filter.mp hjt).2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht hit, ht hjt⟩, hij, hm⟩
    have hc' : cheaper c (i, j) ∈ d := mem_image_of_mem _ he
    unfold cheaper at hc'
    split at hc'
    · exact hid hc'
    · exact hjd hc'
  refine ⟨fun _ hi => ht (mem_sdiff.mp hi).1, ?_, ?_⟩
  · intro i hi j hj hne hm
    rcases lt_or_gt_of_ne hne with h | h
    · exact ho i hi j hj h hm
    · obtain ⟨p, hpi, hpj⟩ := hm
      exact ho j hj i hi h ⟨p, hpj, hpi⟩
  · refine hs.trans ?_
    unfold score
    change gain s c y - loss s R c y ≤ ∑ i ∈ t \ d, c i
    rw [hg, sum_sdiff_eq_sub hd]
    exact sub_le_sub_left hd' _

theorem extract (s : Family) (R : Rectangles) (c z : Values)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) :
    ∃ u : Family, u ⊆ s ∧
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬(R i).Meets (R j)) ∧
      gain s c z - loss s R c z ≤ ∑ i ∈ u, c i :=
  ⟨produce s R c z,produce_ok s R c z hc hz⟩

end MWISR.Extraction
