module

public import Bands.Plans
public import Bands.Choice
public import Double.Count

@[expose] public section

/-! Bounding the complete direct loss. The weighted charges are kept
separate from the geometric induction and count repeated tests by label. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

lemma line_cost {rect : ℕ → Box} {w : ℕ → ℝ} {F I : Finset ℕ}
    {L : ℝ} {cuts : Finset ℝ}
    (p : 0 < L) (pos : ∀ i ∈ F, 0 ≤ w i)
    (count : cuts.card ≤ 2) (low : ∀ x ∈ cuts, Low rect w F L x)
    (sub : I ⊆ F) (covered : ∀ i ∈ I, ∃ x ∈ cuts, (rect i).X.hit x) :
    (∑ i ∈ I, w i) ≤ (2 / L) * (∑ i ∈ F, w i) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply group_flat (fun i z => (rect i).X.hit z)
    (fun _ hi => pos _ (sub hi)) covered (by exact_mod_cast count)
    (div_nonneg (sum_nonneg pos) p.le)
  intro z hz
  have s : (I.filter fun i => (rect i).X.hit z) ⊆
      (F.filter fun i => (rect i).X.hit z) := filter_subset_filter _ sub
  apply le_trans (sum_le_sum_of_subset_of_nonneg s
    (fun _ hi _ => pos _ (mem_filter.mp hi).1))
  apply (le_div_iff₀ p).mpr
  rw [mul_comm]
  exact low z hz

variable {B : Problem} {R : Result}

lemma Valid.nn (v : Valid B) (i : ℕ) (hi : i ∈ B.light) : 0 ≤ B.w i :=
  (v.positive _ (mem_union_right _ hi)).le

lemma mass_tests (v : Valid B) (loc : Local B B.Q R)
    (bounds : Budget R (2*B.D) B.D (B.heavy.card * B.D^4)) :
    (∑ T ∈ R.tests, ∑ i ∈ T.members, B.w i) ≤
      (2*B.D:ℝ) * (∑ i ∈ B.light, B.w i) := by
  calc
    _ = ∑ T ∈ R.tests, ∑ i ∈ B.light with i ∈ T.members, B.w i := by
      refine sum_congr rfl ?_
      intro T ht
      have e : (B.light.filter fun i => i ∈ T.members) = T.members := by
        ext i
        exact mem_filter.trans ⟨And.right,fun h => ⟨(loc.tests _ ht).2.sub h,h⟩⟩
      rw [e]
    _ = ∑ i ∈ B.light, ∑ T ∈ R.tests with i ∈ T.members, B.w i := by
      simp_rw [sum_filter]
      exact sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      apply sum_by_card (fun _ _ => le_rfl) (v.nn i hi)
      exact_mod_cast bounds.tests i

def byTest (R : Result) (B : Problem) (i : ℕ) := ∃ T ∈ R.tests, T.hits B i
def byOmit (R : Result) (B : Problem) (i : ℕ) :=
  ∃ P ∈ R.omitted, (B.rect i).within P

lemma paid_tests (v : Valid B) (loc : Local B B.Q R)
    (bounds : Budget R (2*B.D) B.D (B.heavy.card * B.D^4)) :
    Pays B.light B.w (byTest R B)
      ((4 * B.D / B.L) * (∑ i ∈ B.light, B.w i)) := by
  intro I sub hit
  calc
    (∑ i ∈ I, B.w i) ≤ ∑ T ∈ R.tests, (2 / B.L) * (∑ i ∈ T.members, B.w i) := by
      apply group_sum (fun i (T : Test) => T.hits B i) (fun i hi => v.nn i (sub hi)) hit
      intro T hT
      have ok := (loc.tests _ hT).2
      exact line_cost (rect := B.rect) v.Lpos (fun _ h => v.nn _ (ok.sub h)) ok.count
        ok.cheap (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
    _ = (2 / B.L) * (∑ T ∈ R.tests, ∑ i ∈ T.members, B.w i) := (mul_sum _ _ _).symm
    _ ≤ (2 / B.L) * ((2*B.D:ℝ) * (∑ i ∈ B.light, B.w i)) :=
      mul_le_mul_of_nonneg_left (mass_tests v loc bounds) (div_nonneg (by norm_num) v.Lpos.le)
    _ = _ := by ring

lemma paid_omissions (v : Valid B) (loc : Local B B.Q R)
    (bounds : Budget R (2*B.D) B.D (B.heavy.card * B.D^4)) :
    Pays B.light B.w (byOmit R B) (B.heavy.card * B.L * B.cap) := by
  intro I sub hit
  have cnt : R.omitted.card ≤ B.heavy.card * B.D^4 := by
    have s := bounds.size
    unfold Result.size at s
    omega
  have realcnt : (R.omitted.card : ℝ) ≤ B.heavy.card * B.L := by
    unfold Problem.L
    exact_mod_cast cnt
  apply group_flat (fun i P => (B.rect i).within P) (fun i hi => v.nn i (sub hi))
    hit realcnt v.cap_nonneg
  intro P hp
  obtain ⟨fit,bad⟩ := loc.omitted P hp
  rcases bad with x|y
  · refine le_trans ?_ (v.gapX P.X fit.1 x)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨sub m,e.1⟩
    · exact fun i hi _ => v.nn i (mem_filter.mp hi).1
  · refine le_trans ?_ (v.gapY P.Y fit.2 y)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨sub m,e.2⟩
    · exact fun i hi _ => v.nn i (mem_filter.mp hi).1

lemma direct_loss (v : Valid B) (loc : Local B B.Q R)
    (bounds : Budget R (2*B.D) B.D (B.heavy.card * B.D^4)) :
    (∑ i ∈ R.drop B, B.w i) ≤
      (4 * B.D / B.L) * (∑ i ∈ B.light, B.w i) + B.heavy.card * B.L * B.cap := by
  apply (paid_tests v loc bounds).either (paid_omissions v loc bounds)
    (R.drop B) (filter_subset _ _)
  intro i hi
  exact (mem_filter.mp hi).2.symm

end Bands
