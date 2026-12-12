module

public import Growth.Exponential
public import Glue.Local
public import Markers.Tuning
public import Inner.Candidates
public import Layer.Powers

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

open GridMW

/-! All bounds in this section hold uniformly for fixed α.
The input may be any family of invocations, indexed by ι. -/
variable {ι : Type*} {b f g h : ι → ℕ}
variable {α : ℝ}

lemma Poly.round (x : Poly b f) (r : ℝ) :
    Poly b (fun i => ⌈(f i:ℝ) * r⌉₊) := by
  refine (x.mul (const b ⌈r⌉₊)).mono ?_
  intro i
  rw [Nat.ceil_le, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

lemma degree_D (b : ι → ℕ) (α : ℝ) :
    Poly (len b) (fun i => (parameters α (b i)).D) := by
  refine ((const _ (overhead α)).add
    ((refl (len b)).add (const _ (Nat.clog 2 (trials α))))).mono ?_
  intro i
  apply (scale_log (α := α) (b i)).trans
  have m : Nat.clog 2 (b i) ≤ len b i :=
    Nat.clog_le_of_le_pow ((Nat.le_add_right _ _).trans (len_bound _ _))
  omega

lemma anchors (b : ι → ℕ) (α : ℝ) :
    Poly (len b) (fun i => (parameters α (b i)).g) :=
  (const _ 2).add (((degree_D b α).pow 32).pow (trials α + 2))

lemma capacity (pg : Poly b g) : Poly b (fun i => Layer.capacity (g i)) :=
  ((const _ 2).mul (pg.add (const _ 1))).pow 2

def maxProfit (a : Scale) : ℕ :=
  ⌈(Layer.capacity a.g : ℝ) * a.Γ^(a.T+1) / a.α⌉₊

lemma maxProfit_eq (t : Inner.Task) : maxProfit t.A.scale = t.J := rfl

lemma profits (b : ι → ℕ) (α : ℝ) :
    Poly (len b) (fun i => maxProfit (parameters α (b i))) := by
  have num := (capacity (anchors b α)).mul
    ((((degree_D b α).pow 4).pow 8).pow (trials α+1))
  refine (num.round (1/α)).mono ?_
  intro i
  simp only [maxProfit,Nat.cast_mul,Nat.cast_pow, mul_one_div]
  exact le_rfl

lemma short_size (pg : Poly b g) (pj : Poly b f) (t : ℕ) :
    Poly b (fun i => Layer.listBound (g i) (f i) t) :=
  (((pg.add pj).add (const _ 2)).pow (Layer.listExponent t)).mono
    (fun _ => Layer.list_power _ _ _)

lemma log_capacity (pg : Poly b g) : Poly (len b) (fun i => levels (g i)) := by
  refine (capacity pg).log.mono ?_
  intro i
  exact Nat.clog_le_of_le_pow ((Nat.le_add_right _ 2).trans
    (len_bound (fun i => Layer.capacity (g i)) i))

lemma inverse_discount (pg : Poly b g) (α : ℝ) :
    Poly (len b) (fun i => ⌈1/discount α (g i)⌉₊) := by
  refine (((log_capacity pg).add (const _ 1)).round (1/(α/2))).mono ?_
  intro i
  rw [discount,div_div_eq_mul_div,one_mul,Nat.cast_add,Nat.cast_one,mul_one_div]

end Growth
