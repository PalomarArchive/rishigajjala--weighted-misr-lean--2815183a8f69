module

public import MWISR.AlgOptimal

@[expose] public section

/-!
A comparison on the support of an optimum. To bound a family inside i,
remove xᵢ units at i and replace them with a scaled version of the family.
This proof uses primal optimality only.
-/

noncomputable section
open Classical Finset
namespace MWISR.PackingLP

/-- Multiplicity on a subfamily, extended by zero to the input family. -/
def extendMass (u : Family) (m : Mass) : Values :=
  fun j => if j ∈ u then (m j : ℝ) else 0

private lemma mass_profit {u s : Family} (hus : u ⊆ s) (m : Mass) (c : Values) :
    (∑ j ∈ s, c j * extendMass u m j) = ∑ j ∈ u, (m j : ℝ) * c j := by
  symm
  apply sum_subset_zero_on_sdiff hus
  · intro j hj
    simp [extendMass, (mem_sdiff.mp hj).2]
  · intro j hj
    simp [extendMass, hj, mul_comm]

private lemma mass_load {u s : Family} (hus : u ⊆ s) (m : Mass)
    (R : Rectangles) (p : Point) :
    (∑ j ∈ s with (R j).Hit p, extendMass u m j) =
      ((∑ j ∈ u with (R j).Hit p, m j) : ℕ) := by
  let a := s.filter (fun j => (R j).Hit p)
  have h : a.filter (fun j => j ∈ u) = u.filter (fun j => (R j).Hit p) := by
    ext j
    simp only [a, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hus h.1, h.2⟩, h.1⟩⟩
  unfold extendMass
  rw [Nat.cast_sum, ← h, sum_filter (fun j => j ∈ u)]

/-- Scale each inner multiplicity by k and remove the old contribution at i.
This definition also handles an inner family that contains i itself. -/
def replace (x : Values) (i : ℕ) (u : Family) (m : Mass) (k : ℝ) : Values :=
  fun j => (x j - if j = i then x i else 0) + k * extendMass u m j

private lemma replacement_feasible {s u : Family} {R : Rectangles}
    {x : Values} {i h : ℕ} {m : Mass} {k : ℝ} (hx : Feas s R x) (hi : i ∈ s)
    (hus : u ⊆ s) (hin : ∀ j ∈ u, (R j).Inside (R i)) (hd : DepthAtMost u R m h)
    (hk : 0 ≤ k) (hscale : k * (h : ℝ) = x i) :
    Feas s R (replace x i u m k) := by
  constructor
  · intro j hj
    have hm : 0 ≤ extendMass u m j := by
      unfold extendMass
      split <;> positivity
    apply add_nonneg _ (mul_nonneg hk hm)
    by_cases hji : j = i
    · simp [hji]
    · simpa only [ite_eq_right hji, sub_zero] using hx.1 j hj
  · intro p
    unfold replace
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', ← mul_sum, mass_load hus]
    by_cases hpi : (R i).Hit p
    · rw [ite_eq_left (mem_filter.mpr ⟨hi, hpi⟩)]
      have he : ((∑ j ∈ u with (R j).Hit p, m j : ℕ) : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast hd p
      have hle := mul_le_mul_of_nonneg_left he hk
      rw [hscale] at hle
      linarith only [hx.2 p, hle]
    · have hempty : u.filter (fun j => (R j).Hit p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨hju, hpj⟩ := mem_filter.mp hj
        exact hpi (hin j hju p hpj)
      have hni : i ∉ s.filter (fun j => (R j).Hit p) :=
        fun hmem => hpi (mem_filter.mp hmem).2
      rw [ite_eq_right hni, hempty, sum_empty, Nat.cast_zero, mul_zero, sub_zero, add_zero]
      exact hx.2 p

private lemma replacement_profit {s u : Family} (c x : Values) {i : ℕ}
    (hi : i ∈ s) (hus : u ⊆ s) (m : Mass) (k : ℝ) :
    gain s c (replace x i u m k) =
      gain s c x - c i * x i + k * (∑ j ∈ u, (m j : ℝ) * c j) := by
  have hsing : (∑ j ∈ s, c j * (if j = i then x i else 0)) = c i * x i := by
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hji
      simp [hji]
  rw [← mass_profit hus, ← hsing]
  unfold gain replace
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  ring

/-- On the positive support of an optimum, the aggregate price bound holds
for every choice of multiplicities, even when some multiplicities vanish. -/
theorem nested_of_optimal {s t : Family} {R : Rectangles} {c x : Values} {m : Mass}
    (hx : Optimal s R c x) (ht : t ⊆ s) (hpos : ∀ i ∈ t, 0 < x i) : Nested t R m c := by
  intro i hi u hu hin h hd
  have hus := Subset.trans hu ht
  by_cases h0 : h = 0
  · have he : ∀ j ∈ u, m j = 0 := by
      intro j hj
      let p := ((R j).X.lo, (R j).Y.lo)
      have hmem : j ∈ u.filter (fun a => (R a).Hit p) := mem_filter.mpr ⟨hj, corner _⟩
      have hle : m j ≤ h := (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hmem).trans (hd p)
      exact Nat.eq_zero_of_le_zero (hle.trans h0.le)
    rw [h0, Nat.cast_zero, zero_mul, sum_eq_zero (fun j hj => by simp [he j hj])]
  have hhr : 0 < (h : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  let k := x i / (h : ℝ)
  have hk : 0 < k := div_pos (hpos i hi) hhr
  have hscale : k * (h : ℝ) = x i := div_mul_cancel₀ _ hhr.ne'
  have hf := replacement_feasible hx.1 (ht hi) hus hin hd hk.le hscale
  have hle := hx.2 _ hf
  rw [replacement_profit c x (ht hi) hus] at hle
  apply le_of_mul_le_mul_left _ hk
  rw [← mul_assoc k (h : ℝ), hscale]
  linarith only [hle]

end MWISR.PackingLP
