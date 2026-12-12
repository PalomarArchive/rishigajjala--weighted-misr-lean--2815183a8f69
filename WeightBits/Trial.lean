module

public import WeightBits.Width
public import Global.Weights

@[expose] public section

/-!
# Numerical data and integer tests at a trial

A single budget handles all stages, including empty ones. The denominator
of the tariff is a power of Γ with a nonnegative exponent. Only the
maximum input weight and powers with polynomial-length representations
are needed. Thresholds and subset sums are computed before any comparison
packing is chosen.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

def roundingUnit (A : Board) (B : Trial) (j : ℕ) :=
  A.scale.α * B.lower j / Layer.capacity A.scale.g

structure Digits (A : Board) (B : Trial) (j t : ℕ) : Prop where
  best : Fits t A.best
  sums : ∀ I ⊆ A.labels, Fits t (A.W I)
  prices : Prices A.cloud t
  powers : ∀ k ≤ WeightBits.powers A.scale, Fits t (A.scale.Γ^k)
  visible : ∀ i ∈ A.labels, Test t (A.scale.α * A.best) ((A.labels.card:ℝ) * A.w i)
  bucket : ∀ i ∈ A.labels, ∀ k < A.scale.D-4, Test t (A.scale.Γ^k * A.w i) A.best
  lower : Fits t (B.lower j)
  upper : Fits t (B.upper j)
  cap : Fits t (B.cap A.scale j)
  threshold : Fits t (A.scale.Γ * B.upper j)
  unit : Fits t (roundingUnit A B j)
  grid : A.scale.g ≤ 2^t
  capacity : Layer.capacity A.scale.g ≤ 2^t
  J : Growth.maxProfit A.scale ≤ 2^t
  small : ∀ S ⊆ A.cloud.atoms, Test t (∑ u ∈ S, A.cloud.price u)
    (A.scale.Γ * B.upper j)
  scan : ∀ S ⊆ A.cloud.atoms, Test t (B.cap A.scale j) (∑ u ∈ S, A.cloud.price u)
  round : ∀ I ⊆ A.labels, Test t (A.W I) (roundingUnit A B j)
  compare : ∀ I ⊆ A.labels, ∀ J ⊆ A.labels, Test t (A.W I) (A.W J)

variable {A : Board} {B : Trial} {t d r j : ℕ}

lemma unit_pos (h : A.Valid) (b : B.Valid A) (j : ℕ) :
    0 < roundingUnit A B j := by
  have n : 0 < Layer.capacity A.scale.g := by unfold Layer.capacity; positivity
  exact div_pos (mul_pos h.scales.pos (b.positive _)) (cast_pos n)

lemma Encoded.gamma (e : Encoded A d) : Fits d A.scale.Γ := by
  simpa only [pow_one] using e.powers 1 (by unfold WeightBits.powers; omega)

lemma Encoded.tariff (e : Encoded A d) (h : A.Valid) (hr : r < A.scale.T)
    (hj : j ≤ A.scale.D) : Fits (d+d+d) (A.tariff r j) := by
  have bound := Nat.mul_le_mul_right A.scale.T
    (Nat.add_le_add_right (Nat.sub_le A.scale.D j) 1)
  have a : r ≤ WeightBits.powers A.scale := by unfold WeightBits.powers; omega
  have b : (A.scale.D-j+1)*A.scale.T ≤ WeightBits.powers A.scale := by unfold WeightBits.powers; omega
  rw [Board.tariff,ite_eq_left hj]
  exact (e.best.mul (e.powers _ a)).div (e.powers _ b) (pow_pos h.scales.gp _)

lemma Encoded.maxProfit (e : Encoded A d) (h : A.Valid) :
    Growth.maxProfit A.scale ≤ 2^(d+d+d) :=
  ((e.capacity.mul (e.powers (A.scale.T+1) (by unfold WeightBits.powers; omega))).div
    e.tolerance h.scales.pos).ceil

theorem Encoded.digits (e : Encoded A d) (h : A.Valid) (hr : r < A.scale.T)
    (hj : j ≤ A.scale.D) : Digits A (A.trial r) j (10*d) := by
  let B := A.trial r
  have m : Fits (d+d+d) (B.lower j) := e.tariff h hr hj
  have upper : Fits (d+(d+d+d)) (B.upper j) :=
    (e.powers A.scale.T (by unfold WeightBits.powers; omega)).mul m
  have cap : Fits (d+d+d+d) (B.cap A.scale j) := m.div e.gamma h.scales.gp
  have threshold := e.gamma.mul upper
  have cp : 0 < Layer.capacity A.scale.g := by unfold Layer.capacity; positivity
  have unit : Fits (d+(d+d+d)+d) (roundingUnit A B j) :=
    (e.tolerance.mul m).div e.capacity (cast_pos cp)
  refine ⟨e.best.mono (by omega),fun _ m => (e.sums _ m).mono (by omega),
    fun _ m => (e.prices _ m).mono (by omega),fun _ k => (e.powers _ k).mono (by omega),
    ?_,?_,m.mono (by omega),upper.mono (by omega),cap.mono (by omega),
    threshold.mono (by omega),unit.mono (by omega),e.grid.trans (grow (by omega)),?_,
    (e.maxProfit h).trans (grow (by omega)),?_,?_,?_,?_⟩
  · intro i k
    exact ((e.tolerance.mul e.best).test (e.n.mul (e.weights i k))).mono (by omega)
  · intro i u k hk
    exact (((e.powers k (by unfold WeightBits.powers; omega)).mul (e.weights i u)).test e.best).mono
      (by omega)
  · have z := e.capacity.ceil
    rw [Nat.ceil_natCast] at z
    exact z.trans (grow (by omega))
  · exact fun _ s => ((e.prices _ s).test threshold).mono (by omega)
  · exact fun _ s => (cap.test (e.prices _ s)).mono (by omega)
  · exact fun _ s => ((e.sums _ s).test unit).mono (by omega)
  · exact fun _ u _ v => ((e.sums _ u).test (e.sums _ v)).mono (by omega)

lemma Digits.small_box (a : Digits A B j t) (Q : CutCount.Box) :
    ∃ u v : ℕ, u ≤ 2^t ∧ v ≤ 2^t ∧ (Small A B j Q ↔ u ≤ v) := by
  obtain ⟨u,v,p,q,r,_⟩ := a.small (A.cloud.inside Q) (filter_subset _ _)
  exact ⟨u,v,p,q,r⟩

lemma Digits.scan_integer (a : Digits A B j t) (x : Atom → ℝ)
    {U : Finset Atom} (s : U ⊆ A.cloud.atoms) (z : ℝ) :
    ∃ u v : ℕ, u ≤ 2^t ∧ v ≤ 2^t ∧
      (B.cap A.scale j ≤ (∑ i ∈ U with x i ≤ z, A.cloud.price i) ↔ u ≤ v) := by
  obtain ⟨u,v,p,q,r,_⟩ := a.scan _ ((filter_subset (fun i => x i ≤ z) U).trans s)
  exact ⟨u,v,p,q,r⟩

lemma Digits.round_integer (a : Digits A B j t) (h : A.Valid) (b : B.Valid A)
    {I : IDSet} (s : I ⊆ A.labels) :
    ∃ u v : ℕ, u ≤ 2^t ∧ v ≤ 2^t ∧ 0 < v ∧
      ⌊A.W I / roundingUnit A B j⌋₊ = u/v ∧ u/v ≤ 2^t := by
  obtain ⟨u,v,p,q,_,_,k⟩ := a.round I s
  exact ⟨u,v,p,q,k (unit_pos h b j)⟩

end GridMW.WeightBits
