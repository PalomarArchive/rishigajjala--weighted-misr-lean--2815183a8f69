module

public import Growth.Parameters
public import Small.Size

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

open GridMW

def listSize (a : Scale) :=
  Layer.listBound a.g (maxProfit a) (rankHeight a.α)

def lengthBound (a : Scale) := Nat.log2 (2*(listSize a + 1))+1

def factor (a : Scale) :=
  Short.coefficient (4 * 8 ^ a.k) * (⌈1/discount a.α a.g⌉₊ + 1)

def searchBound (a : Scale) := 2^(104 * factor a * lengthBound a ^ 4)

variable {ι : Type*} {α : ℝ}
variable {Z : Short.Problem} {V : Short.Ids} {a : Scale}

lemma list_poly (b : ι → ℕ) (α : ℝ) :
    Poly (len b) (fun i => listSize (parameters α (b i))) :=
  short_size (anchors _ _) (profits _ _) (rankHeight α)

lemma bit_poly (b : ι → ℕ) (α : ℝ) :
    Poly (len (len b)) (fun i => lengthBound (parameters α (b i))) :=
  (list_poly b α).bits

lemma factor_poly (b : ι → ℕ) (α : ℝ) :
    Poly (len (len b)) (fun i => factor (parameters α (b i))) :=
  (const _ (Short.coefficient (4 * 8^(32*(trials α+3)+1)))).mul
    ((inverse_discount (anchors b α) α).add (const _ 1))

theorem search_poly (b : ι → ℕ) (α : ℝ) :
    Poly b (fun i => searchBound (parameters α (b i))) :=
  exponential (((const _ 104).mul (factor_poly b α)).mul ((bit_poly b α).pow 4))

lemma length_le (s : V.card ≤ listSize a) : Short.bits V ≤ lengthBound a := by
  unfold Short.bits lengthBound
  apply Nat.add_le_add_right
  exact (Nat.le_log2 (by omega : 2*(listSize a+1) ≠ 0)).mpr
    ((Nat.log2_self_le (by omega : 2*(V.card+1) ≠ 0)).trans (by omega))

lemma rate_eq (e : Z.d = a.k) : Short.rate Z (discount a.α a.g) = factor a := by
  unfold Short.rate factor
  rw [e]

theorem calls_cap (e : Z.d = a.k) (s : V.card ≤ listSize a) :
    Short.callCount Z (discount a.α a.g) V ≤ searchBound a := by
  apply (Short.callCount_bound _ _ _).trans
  rw [rate_eq e]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length_le s) _))

theorem menu_cap (e : Z.d = a.k) (s : V.card ≤ listSize a) :
    (Short.plan Z V (discount a.α a.g)).menu.card ≤ searchBound a := by
  apply (Short.trial_count_bound _ _ _).trans
  rw [rate_eq e]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 50 ≤ 104))
    ((Nat.pow_le_pow_right (Short.bits_pos V) (by decide : 3 ≤ 4)).trans
      (Nat.pow_le_pow_left (length_le s) _))

theorem budget_cap (e : Z.d = a.k) (s : V.card ≤ listSize a) :
    (Short.plan Z V (discount a.α a.g)).budget ≤ searchBound a := by
  apply (Short.trial_size_bound _ _ _).trans
  rw [rate_eq e]
  apply le_trans _ Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 10 ≤ 104))
    ((Nat.pow_le_pow_right (Short.bits_pos V) (by decide : 2 ≤ 4)).trans
      (Nat.pow_le_pow_left (length_le s) _))

end Growth
