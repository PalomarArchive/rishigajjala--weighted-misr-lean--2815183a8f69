module

public import WeightBits.Weights

@[expose] public section

/-!
# Two ways of representing the point weights

We allow arbitrary supplied fractions for the dual atoms. In the counting
version the existing common scale of the rectangle weights suffices,
multiplied by n². Every claim applies to every subset of atoms, so it also
applies to the partial sums of the greedy anchor scans.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

def Prices (C : Cloud) (b : ℕ) := ∀ I ⊆ C.atoms, Fits b (∑ u ∈ I, C.price u)

structure BinaryPrices (C : Cloud) where
  num : Atom → ℕ
  den : Atom → ℕ
  size : Atom → ℕ
  pos : ∀ u ∈ C.atoms, 0 < den u
  eq : ∀ u ∈ C.atoms, C.price u = (num u : ℝ) / den u
  num_le : ∀ u ∈ C.atoms, num u ≤ 2^size u
  den_le : ∀ u ∈ C.atoms, den u ≤ 2^size u

namespace BinaryPrices
variable {C : Cloud} (p : BinaryPrices C)

def scale := ∏ u ∈ C.atoms, p.den u
def bits := ∑ u ∈ C.atoms, p.size u
def integer (u : Atom) := p.num u * ∏ v ∈ C.atoms.erase u, p.den v

lemma scale_pos : 0 < p.scale := prod_pos p.pos

lemma scale_bound : p.scale ≤ 2^p.bits := by
  rw [scale,bits,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) p.den_le

lemma integer_bound {u : Atom} (m : u ∈ C.atoms) : p.integer u ≤ 2^p.bits := by
  rw [integer,bits,← add_sum_erase _ _ m,pow_add,← prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (p.num_le _ m) (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun _ v => p.den_le _ (mem_of_mem_erase v)))

lemma integer_eq {u : Atom} (m : u ∈ C.atoms) :
    (p.scale : ℝ) * C.price u = p.integer u := by
  have nz := (cast_pos (p.pos _ m)).ne'
  rw [scale,integer,← mul_prod_erase _ _ m,p.eq _ m,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem prices : Prices C (C.atoms.card+p.bits) := by
  intro I s
  have le : (∑ u ∈ I, p.integer u) ≤ C.atoms.card*2^p.bits := by
    rw [← smul_eq_mul]
    exact (sum_le_card_nsmul _ _ _ (fun _ m => p.integer_bound (s m))).trans
      (Nat.mul_le_mul_right _ (card_le_card s))
  refine ⟨∑ u ∈ I, p.integer u,p.scale,p.scale_pos,
    le.trans (product_le Nat.lt_two_pow_self.le le_rfl),
    p.scale_bound.trans (grow (Nat.le_add_left _ _)),?_⟩
  rw [eq_div_iff (cast_pos p.scale_pos).ne',mul_comm,mul_sum,Nat.cast_sum]
  exact sum_congr rfl (fun _ m => p.integer_eq (s m))

end BinaryPrices

def visitBits (n : ℕ) := 12*n^3 + n^2

structure Counts (A : Board) where
  count : Atom → ℕ
  total : (∑ u ∈ A.cloud.atoms, count u) ≤ 12*A.labels.card^3
  price : ∀ u ∈ A.cloud.atoms,
    A.cloud.price u = (count u : ℝ)*A.best / (A.labels.card : ℝ)^2

namespace Counts
variable {A : Board} (c : Counts A) (E : Encoding A.labels A.w)
  {K : ℕ} {I : Finset Atom}

lemma scaled (eq : (E.factor : ℝ)*A.best = K) (s : I ⊆ A.cloud.atoms) :
    (∑ u ∈ I, A.cloud.price u) =
      (((∑ u ∈ I, c.count u) * K : ℕ) : ℝ) / (E.factor * A.labels.card^2 : ℕ) := by
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,← eq]
  have h := (cast_pos E.factor_pos).ne'
  calc
    _ = ∑ u ∈ I, (c.count u : ℝ)*A.best / (A.labels.card:ℝ)^2 :=
      sum_congr rfl fun _ m => c.price _ (s m)
    _ = _ := by
      rw [mul_left_comm _ (E.factor:ℝ),mul_div_mul_left _ _ h]
      simp only [div_eq_mul_inv,← sum_mul]

lemma sum_bound (s : I ⊆ A.cloud.atoms) :
    (∑ u ∈ I, c.count u) ≤ 12*A.labels.card^3 :=
  (sum_le_sum_of_subset s).trans c.total

theorem prices (h : A.Valid) (ne : A.labels.Nonempty) (c : Counts A) :
    Prices A.cloud (E.bits+visitBits A.labels.card) := by
  obtain ⟨K,_,k,e⟩ := best_integer E h ne
  intro I s
  refine ⟨(∑ u ∈ I, c.count u) * K,E.factor * A.labels.card^2,
    Nat.mul_pos E.factor_pos (pow_pos (card_pos.mpr ne) _),?_,?_,c.scaled E e s⟩
  · rw [mul_comm]
    exact product_le k ((c.sum_bound s).trans
      ((Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le))
  · exact product_le (factor_bound E)
      ((Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)

end Counts

end GridMW.WeightBits
