module

public import WeightBits.Arithmetic
public import Global.Groups

@[expose] public section

/-!
# One common scale for every table price

The price stored for any box is the weight of a subset of the input.
It can therefore be read as an integer on the input scale, independently
of the number of substitutions in the table.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

variable {s : IDSet} {w : MWISR.Values} (e : Encoding s w) {i : ℕ} {I J : IDSet}

def cleared (i : ℕ) : ℕ := (∏ k ∈ s.erase i, e.den k) * e.num i

def clearedSum (I : IDSet) : ℕ := ∑ i ∈ I, cleared e i

theorem factor_bound : e.factor ≤ 2^e.bits := by
  rw [Encoding.factor,Encoding.bits,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i m =>
    (e.den_lt _ m).le.trans (grow (Nat.le_add_left _ _))

theorem cleared_bound (m : i ∈ s) : cleared e i ≤ 2^e.bits := by
  have k := (e.costs i m).2.2
  rw [e.cleared_eq m] at k
  exact Nat.cast_le.mp k

theorem cleared_eq (m : i ∈ s) : (e.factor : ℝ) * w i = cleared e i := e.cleared_eq m

theorem clearedSum_eq (h : I ⊆ s) :
    (e.factor : ℝ) * (∑ i ∈ I, w i) = clearedSum e I := by
  rw [mul_sum,clearedSum,Nat.cast_sum]
  exact sum_congr rfl fun _ m => cleared_eq e (h m)

theorem clearedSum_bound (h : I ⊆ s) : clearedSum e I ≤ s.card * 2^e.bits := by
  rw [← smul_eq_mul]
  exact (sum_le_card_nsmul _ _ _ (fun _ m => cleared_bound e (h m))).trans
    (Nat.mul_le_mul_right _ (card_le_card h))

theorem compare_subsets (p : I ⊆ s) (q : J ⊆ s) :
    (∑ i ∈ I, w i) ≤ (∑ i ∈ J, w i) ↔ clearedSum e I ≤ clearedSum e J := by
  rw [← mul_le_mul_iff_right₀ (cast_pos e.factor_pos),clearedSum_eq e p,clearedSum_eq e q]
  exact Nat.cast_le

theorem subset_fits (h : I ⊆ s) : Fits (s.card+e.bits) (∑ i ∈ I, w i) := by
  refine ⟨clearedSum e I,e.factor,e.factor_pos,
    (clearedSum_bound e h).trans (product_le Nat.lt_two_pow_self.le le_rfl),
    (factor_bound e).trans (grow (Nat.le_add_left _ _)),?_⟩
  rw [eq_div_iff (cast_pos e.factor_pos).ne',mul_comm]
  exact clearedSum_eq e h

theorem weight_fits (m : i ∈ s) : Fits e.bits (w i) := by
  refine ⟨cleared e i,e.factor,e.factor_pos,cleared_bound e m,factor_bound e,?_⟩
  rw [eq_div_iff (cast_pos e.factor_pos).ne',mul_comm]
  exact cleared_eq e m

variable {A : Board} (E : Encoding A.labels A.w)

theorem best_integer (h : A.Valid) (ne : A.labels.Nonempty) :
    ∃ K : ℕ, 0 < K ∧ K ≤ 2^E.bits ∧ (E.factor : ℝ) * A.best = K := by
  obtain ⟨i,m,eq⟩ := exists_mem_eq_sup' ne A.w
  rw [Board.best,dite_eq_left ne,eq]
  refine ⟨cleared E i,?_,cleared_bound E m,cleared_eq E m⟩
  have pos := mul_pos (cast_pos E.factor_pos) (h.weights _ m)
  rw [cleared_eq E m] at pos
  exact Nat.cast_pos.mp pos

theorem best_fits (ne : A.labels.Nonempty) : Fits E.bits A.best := by
  obtain ⟨i,m,eq⟩ := exists_mem_eq_sup' ne A.w
  rw [Board.best,dite_eq_left ne,eq]
  exact weight_fits E m

end GridMW.WeightBits
