module

public import WeightBits.Solution
public import Counting.Cover

@[expose] public section

/-!
# Integer arithmetic of the counting grid

The ceiling for a demand uses one integer division after cancelling the
common factor of the input weights. The score and energy bounds apply at
every iteration, including the iterations after the algorithm has stopped
adding points.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits
open Points

variable {X : Instance} (a : Ready X) (E : Encoding X.s X.w)
  {i K k : ℕ}

lemma needs_test (a : Ready X) (m : i ∈ X.s) (e : (E.factor : ℝ)*X.W = K) (k : ℕ) :
    X.need i ≤ k ↔ X.n*cleared E i ≤ k*K := by
  rw [a.need_iff,← mul_le_mul_iff_right₀ (cast_pos E.factor_pos)]
  rw [mul_left_comm (E.factor:ℝ) (X.n:ℝ),cleared_eq E m,
    mul_left_comm (E.factor:ℝ) (k:ℝ),e]
  exact_mod_cast Iff.rfl

lemma needs_division (a : Ready X) (m : i ∈ X.s) (e : (E.factor : ℝ)*X.W = K) (p : 0 < K) :
    X.need i = (X.n*cleared E i+K-1)/K := by
  have both (k : ℕ) : X.need i ≤ k ↔ (X.n*cleared E i+K-1)/K ≤ k := by
    rw [needs_test E a m e,Nat.div_le_iff_le_mul p]
    omega
  exact le_antisymm ((both _).mpr le_rfl) ((both _).mp le_rfl)

lemma top_scaled (a : Ready X) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2^E.bits ∧ (E.factor : ℝ)*X.W = K := by
  obtain ⟨i,m,h⟩ := exists_mem_eq_sup' a.ne X.w
  rw [Instance.W,dite_eq_left a.ne,h]
  refine ⟨cleared E i,?_,cleared_bound E m,cleared_eq E m⟩
  have pos := mul_pos (cast_pos E.factor_pos) (a.pos i m)
  rw [cleared_eq E m] at pos
  exact Nat.cast_pos.mp pos

lemma seen_le (a : Ready X) (i k : ℕ) : X.seen (X.visit k) i ≤ k := by
  refine le_trans (sum_le_sum_of_subset (filter_subset _ _)) ?_
  rw [a.count]
  exact visit_length _ _

lemma energy_le (a : Ready X) (k : ℕ) : X.energy (X.visit k) ≤ X.n^2 * 2^X.n := by
  induction k with
  | zero => exact a.initial
  | succ k ih =>
    exact ((Nat.le_add_right _ _).trans_eq (a.step k)).trans ih

def visitBoard (X : Instance) (ε : ℝ) : Board :=
  build X.s X.R X.w X.price (parameters (tolerance ε) X.n)

def gridCounts (a : Ready X) (ε : ℝ) : Counts (visitBoard X ε) where
  count := X.run.count
  total := (a.count _).le.trans (visit_length _ _)
  price := fun _ _ => rfl

lemma visit_valid (a : Ready X) {ε : ℝ} (he : 0 < ε) : (visitBoard X ε).Valid := by
  obtain ⟨hp,hq,_⟩ := choose_tolerance he
  have ok : Budget X.s X.R X.w X.price := feasible a.ne a.pos
  exact build_valid_prices (scale_valid _ hp hq.le) a.pos ok.nonneg ok.cover

structure Initial (X : Instance) (E : Encoding X.s X.w) (d : ℕ) : Prop where
  scale : E.factor ≤ 2^d
  demand : ∃ K : ℕ, 0 < K ∧ K ≤ 2^d ∧ (E.factor : ℝ)*X.W = K ∧
    ∀ i ∈ X.s, X.n*cleared E i+K ≤ 2^d ∧ X.need i = (X.n*cleared E i+K-1)/K
  length : 12*X.n^3 ≤ 2^d
  seen : ∀ k ≤ 12*X.n^3, ∀ i, X.seen (X.visit k) i ≤ 2^d
  score : ∀ L : List Atom, ∀ u ∈ X.V, X.score L u ≤ 2^d
  energy : ∀ k, X.energy (X.visit k) ≤ 2^d

theorem initial_data (a : Ready X) {d : ℕ} (le : source X.n E.bits 0 + 1 ≤ d) :
    Initial X E d := by
  unfold source visitBits at le
  have size : 12*X.n^3 ≤ 2^d := (by omega : 12*X.n^3 ≤ d).trans Nat.lt_two_pow_self.le
  have eb : 2^E.bits ≤ 2^d := grow (by omega)
  refine ⟨(factor_bound E).trans eb,?_,size,fun k l i => (seen_le a i k).trans (l.trans size),?_,?_⟩
  · obtain ⟨K,p,u,e⟩ := top_scaled E a
    refine ⟨K,p,u.trans eb,e,?_⟩
    intro i m
    refine ⟨?_,needs_division E a m e p⟩
    refine (Nat.add_le_add (Nat.mul_le_mul_left X.n (cleared_bound E m)) u).trans ?_
    rw [← Nat.succ_mul]
    exact (product_le Nat.lt_two_pow_self.le le_rfl).trans (grow (by omega))
  · intro L u m
    refine (score_bound L m).trans ?_
    have leN : X.n ≤ X.n^2 := le_self_pow₀ a.size (by decide)
    exact (product_le Nat.lt_two_pow_self.le le_rfl).trans (grow (by omega))
  · intro k
    exact (energy_le a k).trans ((product_le Nat.lt_two_pow_self.le le_rfl).trans (grow (by omega)))

/-- The same bit length suffices for the initial visit procedure and all
subsequent stages in both orientations. -/
theorem visit_polynomial (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (X : Instance) (E : Encoding X.s X.w), Ready X →
      ∃ d : ℕ, d+1 ≤ (X.n+E.bits+2)^k ∧ Initial X E d ∧ Covered (visitBoard X ε) d := by
  obtain ⟨k,hk⟩ := polynomial (toleranceDen ε)
  refine ⟨k,?_⟩
  intro X E a
  let A := visitBoard X ε
  have h : A.Valid := visit_valid a he
  have ne : A.labels.Nonempty := a.ne
  have at_scale : A.scale = parameters (1/(toleranceDen ε:ℝ)) X.n := by
    change parameters (tolerance ε) X.n = _
    rw [tolerance_eq]
  have data := encoded_counts (A := A) E h ne (toleranceDen_pos ε)
    (tolerance_eq ε) (gridCounts a ε)
  refine ⟨_,?_,initial_data E a ?_,data.covered h⟩
  · change width A.scale (toleranceDen ε) X.n E.bits 0 ≤ _
    rw [at_scale]
    exact hk _ _ 0
  · change source X.n E.bits 0 + 1 ≤ 10*chunk A.scale (toleranceDen ε) X.n E.bits 0
    have := toleranceDen_pos ε
    unfold chunk
    omega

end GridMW.WeightBits
