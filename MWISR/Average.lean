module

public import MWISR.Interface

@[expose] public section

/-!
## Averaging and thinning

Apply the factor 1/4096 to each coordinate before rounding. Gain is linear
and the loss is quadratic, so multiplying the resulting score by 8192 gives
twice the original gain minus 1/2048 of the original loss.
-/

noncomputable section
open Classical Finset
namespace MWISR

def thin (z : Values) : Values := fun i => z i / 4096

private lemma thin_score (s : Family) (R : Rectangles) (c z : Values) :
    8192 * (gain s c (thin z) - loss s R c (thin z)) =
      2 * gain s c z - (1 / 2048) * loss s R c z := by
  rw [mul_sub]
  unfold gain loss
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro i _
    unfold thin
    ring
  · refine sum_congr rfl ?_
    intro e _
    unfold thin
    ring

/-- Pick a highest-scoring vector from the finite table of ticks. -/
def bestTick (s : Family) (R : Rectangles) (c : Values)
    (t : Finset (Bool × ℕ)) (z : Bool × ℕ → Values) : Bool × ℕ :=
  let F := fun u => gain s c (thin (z u)) - loss s R c (thin (z u))
  if hn : t.Nonempty then (exists_max_image t F hn).choose else (false,0)

def selectedVector (s : Family) (R : Rectangles) (c : Values)
    (t : Finset (Bool × ℕ)) (z : Bool × ℕ → Values) :=
  thin (z (bestTick s R c t z))

/-- Some common choice of sign and sample position attains the average score. -/
theorem average (s : Family) (R : Rectangles) (m : Mass) (c : Values) (L : ℕ)
    (t : Finset (Bool × ℕ)) (ht : t.card = 16 * 4^L) (z : Bool × ℕ → Values)
    (hr : ∀ i ∈ s, ∀ u, 0 ≤ z u i ∧ z u i ≤ 64)
    (hg : (∑ u ∈ t, gain s c (z u)) = ∑ i ∈ s, (m i : ℝ) * c i)
    (hl : (∑ u ∈ t, loss s R c (z u)) ≤ 2048 * ∑ i ∈ s, (m i : ℝ) * c i) :
    let y := selectedVector s R c t z
    (∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∑ i ∈ s, (m i : ℝ) * c i) ≤
        131072 * (4 : ℝ)^L * (gain s c y - loss s R c y) := by
  let F := fun u => gain s c (thin (z u)) - loss s R c (thin (z u))
  have hsum : (∑ i ∈ s, (m i : ℝ) * c i) ≤ 8192 * ∑ u ∈ t, F u := by
    unfold F
    rw [mul_sum]
    simp_rw [thin_score]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hg]
    linarith only [hl]
  have hn : t.Nonempty := card_pos.mp (by rw [ht]; positivity)
  let u := bestTick s R c t z
  have hmax : ∀ v ∈ t, F v ≤ F u := by
    unfold u bestTick
    dsimp only
    rw [dite_eq_left hn]
    exact (exists_max_image t F hn).choose_spec.2
  have hle := sum_le_card_nsmul t F (F u) hmax
  rw [nsmul_eq_mul, ht] at hle
  push_cast at hle
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨hlo, hhi⟩ := hr i hi u
    change 0 ≤ z u i/4096 ∧ z u i/4096 ≤ 1
    constructor <;> linarith only [hlo, hhi]
  · change _ ≤ 131072 * (4 : ℝ)^L * F u
    linarith only [hsum, hle]

end MWISR
