module

public import Net.Order
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Bands of a layering

The cut residue is replaced by zero using an additive shift. Surviving
neighbors then have the same quotient. The bounds below do not involve a
limit on the largest layer used.
-/
open Classical Finset
noncomputable section
namespace Net

variable {S T C : Finset ℕ} {j : ℕ → ℕ} {q p k : ℕ} {E H : Graph} {o : OrderKey}

theorem sum_mono_on {w : ℕ → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : T ⊆ S) : (∑ i ∈ T, w i) ≤ ∑ i ∈ S, w i :=
  sum_le_sum_of_subset_of_nonneg h fun i hi _ => hw i hi

theorem sum_union_bound {w : ℕ → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : T ⊆ S) : (∑ i ∈ T ∪ C, w i) ≤ (∑ i ∈ T, w i) + ∑ i ∈ C, w i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right
    (sum_nonneg fun i hi => hw i (h (mem_inter.mp hi).1))

theorem cheap_residue (S : Finset ℕ) (j : ℕ → ℕ) (w : ℕ → ℝ) (hq : 0 < q) :
    ∃ a < q, (q : ℝ) * ∑ i ∈ S with j i % q = a, w i ≤ ∑ i ∈ S, w i := by
  let value (a : ℕ) := ∑ i ∈ S with j i % q = a, w i
  obtain ⟨a,ha,hmin⟩ := exists_min_image (range q) value (nonempty_range_iff.mpr hq.ne')
  refine ⟨a,mem_range.mp ha,?_⟩
  calc
    _ = ∑ _ ∈ range q, value a := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ b ∈ range q, value b := sum_le_sum hmin
    _ = _ := sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt (j i) hq)) w

theorem shift_nonzero {a n : ℕ} (ha : a < q) (hne : n % q ≠ a) :
    (n + (q - a)) % q ≠ 0 := by
  rw [← Nat.mod_add_mod]
  have hn := Nat.mod_lt n (show 0 < q by omega)
  by_cases h : n % q < a
  · rw [Nat.mod_eq_of_lt (show n % q + (q - a) < q by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (show n % q + (q - a) ≥ q by omega)]
  rw [Nat.mod_eq_of_lt (show n % q + (q - a) - q < q by omega)]
  omega

theorem div_step {a b : ℕ} (ha : a ≤ b + 1) (hb : b ≤ a + 1)
    (ra : a % q ≠ 0) (rb : b % q ≠ 0) : a / q = b / q := by
  rcases (show a = b ∨ a = b+1 ∨ b = a+1 by omega) with he | he | he
  · rw [he]
  · subst a
    have hn : ¬ q ∣ b+1 := fun h => ra (Nat.mod_eq_zero_of_dvd h)
    rw [Nat.succ_div,ite_eq_right hn,Nat.add_zero]
  · subst b
    have hn : ¬ q ∣ a+1 := fun h => rb (Nat.mod_eq_zero_of_dvd h)
    rw [Nat.succ_div,ite_eq_right hn,Nat.add_zero]

theorem cheap_band (S : Finset ℕ) (j : ℕ → ℕ) (w : ℕ → ℝ) (hq : 0 < q) :
    ∃ (p : ℕ) (D : Finset ℕ), D ⊆ S ∧
      (q : ℝ) * (∑ i ∈ D, w i) ≤ ∑ i ∈ S, w i ∧
      ∀ x ∈ S \ D, ∀ y ∈ S \ D, j x ≤ j y + 1 → j y ≤ j x + 1 →
        (j x + p) / q = (j y + p) / q := by
  obtain ⟨a,ha,hcost⟩ := cheap_residue S j w hq
  let D := S.filter fun i => j i % q = a
  have hn : ∀ x ∈ S \ D, (j x + (q-a)) % q ≠ 0 := by
    intro x hx
    obtain ⟨hxs,hxd⟩ := mem_sdiff.mp hx
    exact shift_nonzero ha fun he => hxd (mem_filter.mpr ⟨hxs,he⟩)
  refine ⟨q-a,D,filter_subset _ _,hcost,?_⟩
  intro x hx y hy hxy hyx
  exact div_step (by omega) (by omega) (hn x hx) (hn y hy)

theorem layer_count (h : T ⊆ S) (wj : ∀ n, (S.filter (j · = n)).card ≤ k)
    (a d : ℕ) (window : ∀ i ∈ T, a ≤ j i ∧ j i < a + d) : T.card ≤ d*k := by
  have ht : ∀ i ∈ T, j i ∈ Ico a (a+d) := fun i hi => mem_Ico.mpr (window i hi)
  calc
    T.card = ∑ i ∈ T, 1 := card_eq_sum_ones T
    _ = ∑ n ∈ Ico a (a+d), ∑ i ∈ T with j i = n, 1 :=
      (sum_fiberwise_of_maps_to ht (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _ ∈ Ico a (a+d), k := by
      refine sum_le_sum fun n _ => ?_
      rw [← card_eq_sum_ones]
      exact (card_le_card (filter_subset_filter _ h)).trans (wj n)
    _ = d * k := by simp [Nat.card_Ico]

theorem Layered.close_count (g : Layered S E H o j k) {x : ℕ} (hx : x ∈ S) :
    ((earlier S H o x).filter fun y =>
      j y ≤ j x + 1 ∧ j x ≤ j y + 1).card ≤ 3*k := by
  apply layer_count (filter_subset _ _) (g.width x hx) (j x - 1)
  intro i hi
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
  omega

/-- Pair consecutive levels. This permits adding every co-bag edge
whose original ends differ by at most two levels. -/
def Near (H : Graph) (j : ℕ → ℕ) : Graph :=
  fun x y => H x y ∧ j x ≤ j y + 2 ∧ j y ≤ j x + 2

theorem Layered.pairs (g : Layered S E H o j k) :
    Layered S (Near H j) H o (fun i => j i / 2) (2*k) := by
  refine ⟨g.toElim, fun _ _ _ _ h => h.1, ?_, ?_⟩
  · rintro x _ y _ ⟨_,h1,h2⟩
    omega
  · intro x hx n
    apply layer_count (filter_subset _ _) (g.width x hx) (2*n)
    intro i hi
    have he : j i / 2 = n := (mem_filter.mp hi).2
    omega

/-- Complete each band separately after the cheap cut. -/
theorem Layered.bands (g : Layered S E H o j k) (w : ℕ → ℝ) (hq : 0 < q) :
    ∃ (D : Finset ℕ) (F : Graph), D ⊆ S ∧
      (q : ℝ) * (∑ i ∈ D, w i) ≤ ∑ i ∈ S, w i ∧
      Elim (S \ D) F o ∧ Width (S \ D) F o (q*k) ∧
      ∀ x ∈ S \ D, ∀ y ∈ S \ D, E x y → F x y := by
  obtain ⟨b,D,hD,cost,hstep⟩ := cheap_band S j w hq
  let f (v : ℕ) := (j v + b)/q
  let F : Graph := fun x y => H x y ∧ f x = f y
  have sub : S \ D ⊆ S := sdiff_subset
  refine ⟨D,F,hD,cost,(g.toElim.restrict sub).within f,?_,?_⟩
  · intro x hx
    have t : earlier (S \ D) F o x ⊆ earlier S H o x := by
      intro u hu
      obtain ⟨hu',⟨h1,_⟩,h2⟩ := mem_earlier.mp hu
      exact mem_earlier.mpr ⟨sub hu',h1,h2⟩
    apply layer_count t (g.width x (sub hx)) (q*f x - b)
    intro u hu
    have he : f x = (j u + b)/q := (mem_earlier.mp hu).2.1.2
    have h1 := Nat.mul_div_le (j u + b) q
    have h2 := Nat.lt_mul_div_succ (j u + b) hq
    rw [Nat.mul_add, Nat.mul_one] at h2
    rw [he]
    omega
  · intro x hx y hy e
    obtain ⟨h1,h2⟩ := g.diff x (sub hx) y (sub hy) e
    exact ⟨g.cover x (sub hx) y (sub hy) e, hstep x hx y hy h1 h2⟩

end Net
