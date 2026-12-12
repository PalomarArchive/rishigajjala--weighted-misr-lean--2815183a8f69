module

public import LPShare.Weights
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Nonnegative rational arithmetic with an explicit bit budget

A value represented at budget b has a numerator and a positive denominator
at most 2^b. One extra bit covers equality at the upper endpoint.
Fractions need not be reduced. Comparisons and rounding use the very
same two integer cross products.
-/
open Classical Finset
noncomputable section
namespace GridMW.WeightBits

def Fits (b : ℕ) (x : ℝ) : Prop :=
  ∃ p d : ℕ, 0 < d ∧ p ≤ 2^b ∧ d ≤ 2^b ∧ x = (p : ℝ) / d

def Test (b : ℕ) (x y : ℝ) : Prop :=
  ∃ u v : ℕ, u ≤ 2^b ∧ v ≤ 2^b ∧
    (x ≤ y ↔ u ≤ v) ∧ (x < y ↔ u < v) ∧
    (0 < y → 0 < v ∧ ⌊x/y⌋₊ = u/v ∧ u/v ≤ 2^b)

variable {b c p d : ℕ} {x y : ℝ}

lemma grow (h : b ≤ c) : (2 : ℕ)^b ≤ 2^c := Nat.pow_le_pow_right (by decide) h

lemma product_le (u : p ≤ 2^b) (v : d ≤ 2^c) : p*d ≤ 2^(b+c) := by
  rw [pow_add]
  exact Nat.mul_le_mul u v

lemma cast_pos (h : 0 < d) : 0 < (d : ℝ) := Nat.cast_pos.mpr h

lemma nat_floor {p d : ℕ} (h : 0 < d) : ⌊(p : ℝ)/d⌋₊ = p/d := by
  have hd := cast_pos h
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg p) hd.le),
    le_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · exact_mod_cast Nat.div_mul_le_self p d
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ p h

lemma Fits.mono (f : Fits b x) (h : b ≤ c) : Fits c x := by
  obtain ⟨p,d,hd,hp,k,e⟩ := f
  exact ⟨p,d,hd,hp.trans (grow h),k.trans (grow h),e⟩

lemma Fits.int (h : p ≤ 2^b) : Fits b (p : ℝ) :=
  ⟨p,1,by decide,h,Nat.one_le_pow _ _ (by decide),by simp⟩

lemma Fits.small (h : p ≤ b) : Fits b (p : ℝ) :=
  Fits.int (h.trans Nat.lt_two_pow_self.le)

lemma Fits.one (b : ℕ) : Fits b 1 :=
  ⟨1,1,by decide,Nat.one_le_pow _ _ (by decide),Nat.one_le_pow _ _ (by decide),by simp⟩

lemma Fits.mul (f : Fits b x) (g : Fits c y) : Fits (b+c) (x*y) := by
  obtain ⟨p,d,hd,hp,k,rfl⟩ := f
  obtain ⟨r,e,he,hr,l,rfl⟩ := g
  exact ⟨p*r,d*e,Nat.mul_pos hd he,product_le hp hr,product_le k l,
    by rw [Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]⟩

lemma Fits.inv (f : Fits b x) (h : 0 < x) : Fits b x⁻¹ := by
  obtain ⟨p,d,hd,hp,k,rfl⟩ := f
  have pos : 0 < p := by
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at h
  exact ⟨d,p,pos,k,hp,by rw [inv_div]⟩

lemma Fits.div (f : Fits b x) (g : Fits c y) (pos : 0 < y) : Fits (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact f.mul (g.inv pos)

lemma Fits.pow (f : Fits b x) (k : ℕ) : Fits (b*k) (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Fits.one _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul f

lemma Fits.ceil (f : Fits b x) : ⌈x⌉₊ ≤ 2^b := by
  obtain ⟨p,d,hd,hp,_,rfl⟩ := f
  exact Nat.ceil_le.mpr ((div_le_self (Nat.cast_nonneg p)
    (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans (Nat.cast_le.mpr hp))

lemma Fits.test (f : Fits b x) (g : Fits c y) : Test (b+c) x y := by
  obtain ⟨p,d,hd,hp,k,rfl⟩ := f
  obtain ⟨r,e,he,hr,l,rfl⟩ := g
  have u := product_le hp l
  have v : r*d ≤ 2^(b+c) := by rw [add_comm]; exact product_le hr k
  refine ⟨p*e,r*d,u,v,?_,?_,?_⟩
  · rw [div_le_div_iff₀ (cast_pos hd) (cast_pos he)]
    exact_mod_cast Iff.rfl
  · rw [div_lt_div_iff₀ (cast_pos hd) (cast_pos he)]
    exact_mod_cast Iff.rfl
  · intro pos
    have pr : 0 < r := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at pos
    have den := Nat.mul_pos pr hd
    refine ⟨den,?_,(Nat.div_le_self _ _).trans u⟩
    rw [← nat_floor den,Nat.cast_mul,Nat.cast_mul,
      div_eq_mul_inv ((p:ℝ)/d),inv_div,div_mul_div_comm,mul_comm (d:ℝ)]

lemma Test.mono (f : Test b x y) (h : b ≤ c) : Test c x y := by
  obtain ⟨u,v,k,l,a,p,t⟩ := f
  exact ⟨u,v,k.trans (grow h),l.trans (grow h),a,p,fun pos =>
    ⟨(t pos).1,(t pos).2.1,(t pos).2.2.trans (grow h)⟩⟩

end GridMW.WeightBits
