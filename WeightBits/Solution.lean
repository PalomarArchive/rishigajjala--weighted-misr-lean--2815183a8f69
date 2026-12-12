module

public import WeightBits.Trial
public import Growth.Solution

@[expose] public section

/-!
# Polynomial length of the numerical data in the global table

One exponent, chosen for each fixed denominator q of the accuracy 1/q,
works simultaneously for the two orientations, every deleted residue,
every stage, and all possible subsets in all previous answers. No runtime
assumption about an LP solver is made.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

variable {A : Board} {B : Trial} {q d j : ℕ} {u : Inner.Task}

lemma Digits.turn (a : Digits A B j d) : Digits A.turn B j d :=
  ⟨a.best,a.sums,a.prices,a.powers,a.visible,a.bucket,a.lower,a.upper,a.cap,
    a.threshold,a.unit,a.grid,a.capacity,a.J,a.small,a.scan,a.round,a.compare⟩

lemma Digits.candidate (a : Digits u.A u.B u.j d) (h : u.Valid) {i : ℕ}
    (m : i ∈ u.all) :
    ∃ p r : ℕ, p ≤ 2^d ∧ r ≤ 2^d ∧ 0 < r ∧ u.amount i = p/r ∧ p/r ≤ 2^d :=
  a.round_integer h.h h.b (h.payload_ok m).sub

lemma Digits.profit (a : Digits u.A u.B u.j d) (h : u.Valid) {i : ℕ}
    (m : i ∈ u.all) (kind : Bool) : u.profit kind i ≤ 2^d :=
  (h.layer.bound _ m kind).trans a.J

lemma Digits.stored (a : Digits A B j d) {old : Stage}
    (ok : Stored A B (j-1) old) {P : CutCount.Box} (g : A.grid P) (fit : P.within A.outer) :
    Fits d (A.W (old P)) :=
  a.sums _ (ok _ g fit).sub

def Covered (A : Board) (d : ℕ) : Prop :=
  ∀ r < A.scale.T, ∀ j ≤ A.scale.D,
    Digits A (A.trial r) j d ∧ Digits A.turn (A.trial r) j d

theorem Encoded.covered (e : Encoded A d) (h : A.Valid) : Covered A (10*d) := by
  intro r hr j hj
  have a := e.digits h hr hj
  exact ⟨a,a.turn⟩

/-- No extra input for the point prices when they are encoded by visits. -/
theorem polynomial_counts (q : ℕ) (pq : 0 < q) :
    ∃ k : ℕ, ∀ (A : Board) (E : Encoding A.labels A.w),
      A.Valid → A.labels.Nonempty → A.scale = parameters (1/(q:ℝ)) A.labels.card →
      Counts A → ∃ d : ℕ, d+1 ≤ (A.labels.card+E.bits+2)^k ∧ Covered A d := by
  obtain ⟨k,hk⟩ := polynomial q
  refine ⟨k,?_⟩
  intro A E h ne a c
  have acc : A.scale.α = 1/(q:ℝ) := by rw [a]; rfl
  refine ⟨_,?_,(encoded_counts E h ne pq acc c).covered h⟩
  change width A.scale q A.labels.card E.bits 0 ≤ _
  rw [a]
  exact hk A.labels.card E.bits 0

/-- Alternative bound for supplied binary fractions on the atom list. -/
theorem polynomial_binary (q : ℕ) (pq : 0 < q) :
    ∃ k : ℕ, ∀ (A : Board) (E : Encoding A.labels A.w) (p : BinaryPrices A.cloud),
      A.Valid → A.labels.Nonempty → A.scale = parameters (1/(q:ℝ)) A.labels.card →
      ∃ d : ℕ, d+1 ≤ (A.labels.card+E.bits+(A.cloud.atoms.card+p.bits)+2)^k ∧ Covered A d := by
  obtain ⟨k,hk⟩ := polynomial q
  refine ⟨k,?_⟩
  intro A E p h ne a
  have acc : A.scale.α = 1/(q:ℝ) := by rw [a]; rfl
  refine ⟨_,?_,(encoded_binary E ne pq acc p).covered h⟩
  change width A.scale q A.labels.card E.bits (A.cloud.atoms.card+p.bits) ≤ _
  rw [a]
  exact hk _ _ _

def toleranceDen (ε : ℝ) := ⌈10*(2+ε)/ε⌉₊ + 21

lemma toleranceDen_pos (ε : ℝ) : 0 < toleranceDen ε := by unfold toleranceDen; omega

lemma tolerance_eq (ε : ℝ) : tolerance ε = 1/(toleranceDen ε:ℝ) := by
  simp [tolerance,toleranceDen]

end GridMW.WeightBits
