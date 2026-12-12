module

public import WeightBits.Trial

@[expose] public section

/-!
# Explicit integer formulas

Write H = D^32 and z = (D−j+1)T. When point prices are counts times
W/n², W cancels from all point tests. The common input denominator also
cancels from the floor quotient used at a candidate.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

def radix (a : Scale) := a.D^32
def offset (a : Scale) (j : ℕ) := (a.D-j+1)*a.T
def exponent (a : Scale) (k : ℕ) := (radix a)^k

lemma exponent_cast (a : Scale) (k : ℕ) : (exponent a k : ℝ) = a.Γ^k := by
  unfold exponent radix Scale.Γ Scale.L
  rw [← pow_mul (a.D:ℝ) 4 8]
  push_cast
  rfl

variable {A : Board} {q r j K : ℕ} {S : Finset Atom} {I : IDSet}

lemma exponent_pos (h : A.Valid) (k : ℕ) : 0 < exponent A.scale k := by
  apply Nat.cast_pos (α := ℝ) |>.mp
  rw [exponent_cast]
  exact pow_pos h.scales.gp _

lemma cap_eq (A : Board) (r : ℕ) (hj : j ≤ A.scale.D) :
    (A.trial r).cap A.scale j =
      A.best * (exponent A.scale r : ℝ) / exponent A.scale (offset A.scale j+1) := by
  rw [Trial.cap,Board.trial]
  dsimp only
  rw [Board.tariff,ite_eq_left hj,exponent_cast,exponent_cast,pow_succ,div_div]
  rfl

lemma large_threshold (A : Board) (r : ℕ) (hj : j ≤ A.scale.D) :
    A.scale.Γ * (A.trial r).upper j =
      A.best * (exponent A.scale (r+A.scale.T+1) : ℝ) / exponent A.scale (offset A.scale j) := by
  rw [Board.trial]
  dsimp only
  rw [Board.tariff,ite_eq_left hj,exponent_cast,exponent_cast,pow_succ,pow_add]
  unfold offset
  ring

lemma counts_sum (c : Counts A) (s : S ⊆ A.cloud.atoms) :
    (∑ u ∈ S, A.cloud.price u) =
      A.best * ((∑ u ∈ S, c.count u : ℕ) : ℝ) / ((A.labels.card^2 : ℕ) : ℝ) := by
  rw [Nat.cast_pow,Nat.cast_sum,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro u m
  rw [c.price _ (s m),div_eq_mul_inv,mul_comm (c.count u:ℝ)]

lemma cancel_weight {W : ℝ} {a b d f : ℕ} (hw : 0 < W) (hb : 0 < b) (hf : 0 < f) :
    W * (a:ℝ) / b ≤ W * (d:ℝ) / f ↔ a*f ≤ d*b := by
  rw [div_le_div_iff₀ (cast_pos hb) (cast_pos hf),mul_assoc,mul_assoc W,
    mul_le_mul_iff_right₀ hw]
  exact_mod_cast Iff.rfl

lemma cap_compare (h : A.Valid) (ne : A.labels.Nonempty) (c : Counts A) (r : ℕ)
    (hj : j ≤ A.scale.D) (s : S ⊆ A.cloud.atoms) :
    (A.trial r).cap A.scale j ≤ (∑ u ∈ S, A.cloud.price u) ↔
    exponent A.scale r * A.labels.card^2 ≤
      (∑ u ∈ S, c.count u) * exponent A.scale (offset A.scale j+1) := by
  rw [cap_eq _ _ hj,counts_sum c s]
  exact cancel_weight h.top_pos (exponent_pos h _) (pow_pos (card_pos.mpr ne) _)

lemma small_compare (h : A.Valid) (ne : A.labels.Nonempty) (c : Counts A) (r : ℕ)
    (hj : j ≤ A.scale.D) (Q : CutCount.Box) :
    Small A (A.trial r) j Q ↔
    (∑ u ∈ A.cloud.inside Q, c.count u) * exponent A.scale (offset A.scale j) ≤
      exponent A.scale (r+A.scale.T+1) * A.labels.card^2 := by
  rw [Small,Cloud.mass,large_threshold _ _ hj,counts_sum (S := A.cloud.inside Q) c (filter_subset _ _)]
  exact cancel_weight h.top_pos (pow_pos (card_pos.mpr ne) _) (exponent_pos h _)

def dividend (A : Board) (E : Encoding A.labels A.w) (q j : ℕ) (I : IDSet) :=
  clearedSum E I * exponent A.scale (offset A.scale j) * q * Layer.capacity A.scale.g

def divisor (A : Board) (K r : ℕ) := K * exponent A.scale r

lemma scaled_unit (E : Encoding A.labels A.w) (r : ℕ)
    (hj : j ≤ A.scale.D) (acc : A.scale.α = 1/(q:ℝ)) (e : (E.factor : ℝ)*A.best = K) :
    (E.factor:ℝ)*roundingUnit A (A.trial r) j =
      (divisor A K r:ℝ) /
        ((exponent A.scale (offset A.scale j) * q * Layer.capacity A.scale.g:ℕ):ℝ) := by
  unfold roundingUnit divisor
  rw [Board.trial]
  dsimp only
  rw [Board.tariff,ite_eq_left hj,acc,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,← e,
    exponent_cast,exponent_cast]
  unfold offset
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma floor_eq (E : Encoding A.labels A.w) (h : A.Valid) (r : ℕ) (hj : j ≤ A.scale.D)
    (acc : A.scale.α = 1/(q:ℝ)) (e : (E.factor : ℝ)*A.best = K) (pk : 0 < K)
    (s : I ⊆ A.labels) :
    ⌊A.W I / roundingUnit A (A.trial r) j⌋₊ = dividend A E q j I / divisor A K r := by
  have pd : 0 < divisor A K r := Nat.mul_pos pk (exponent_pos h _)
  rw [← nat_floor pd,← mul_div_mul_left (A.W I) _ (cast_pos E.factor_pos).ne',
    scaled_unit E r hj acc e,Board.W,clearedSum_eq E s,div_div_eq_mul_div]
  unfold dividend
  simp only [Nat.cast_mul,mul_assoc]

end GridMW.WeightBits
