module

public import Glue.Deletion
public import Layer.Solution
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {Z : Short.Problem} {D : PackingGrid.Plane} {U I : IDSet}
  {rank : CutCount.Span → ℕ} {g J : ℕ} {α : ℝ}

def levels (g : ℕ) := Nat.clog 2 (Layer.capacity g)
def discount (α : ℝ) (g : ℕ) := (α/2) / ((levels g : ℝ) + 1)

lemma discount_bound (hp : 0 < α) (hq : α ≤ 1/20) (g : ℕ) :
    0 < discount α g ∧ discount α g < 1/2 := by
  unfold discount
  have n : 0 ≤ (levels g:ℝ) := by positivity
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith

lemma level_loss (hp : 0 < α) (hq : α ≤ 1/20) (g : ℕ) :
    1-α/2 ≤ (1-discount α g)^(levels g+1) := by
  have h := (discount_bound hp hq g).2
  have k : ((levels g + 1 : ℕ):ℝ) * discount α g = α/2 := by
    rw [Nat.cast_add,Nat.cast_one,discount,mul_div_cancel₀ _ (by positivity)]
  have b := one_add_mul_le_pow (a := -discount α g) (by linarith) (levels g+1)
  rw [mul_neg,k,← sub_eq_add_neg,← sub_eq_add_neg] at b
  exact b

lemma local_price {X Y : IDSet} {w : Layer.Profits}
    (hp : 0 < α) (hq : α ≤ 1/20) (x : Layer.preserves w (1-α/2) I X)
    (y : Layer.preserves w ((1-discount α g)^(levels g+1)) X Y) :
    Layer.preserves w (1-α) I Y := by
  refine ⟨?_,x.2.trans y.2⟩
  have m : 1-α ≤ (1-α/2)*(1-α/2) := by nlinarith [sq_nonneg α]
  calc
    _ ≤ ((1-α/2)*(1-α/2)) * (Layer.total w false I:ℝ) :=
      mul_le_mul_of_nonneg_right m (by positivity)
    _ = (1-α/2) * ((1-α/2) * (Layer.total w false I:ℝ)) := mul_assoc _ _ _
    _ ≤ (1-α/2) * (Layer.total w false X:ℝ) :=
      mul_le_mul_of_nonneg_left x.1 (by linarith)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (level_loss hp hq g) (by positivity)).trans y.1

abbrev ShortMethod := Short.Problem → ℝ → Layer.Solver

def ShortTheorem (f : ShortMethod) : Prop :=
  ∀ {B : Short.Problem} {D : PackingGrid.Plane} {U : IDSet}
    {rank : CutCount.Span → ℕ} {θ : ℝ},
    Short.Valid B D U rank → 0 < θ → θ < 1/2 → Layer.ShortLists D U B.w θ (f B θ)

def layers (f : ShortMethod) : LocalMethod :=
  fun Z D U g J α =>
    Layer.compute D U Z.w g J (rankHeight α) (f Z (discount α g))

theorem local_correct {f : ShortMethod} (hf : ShortTheorem f) :
    LocalTheorem (layers f) := by
  intro Z D U rank g J α b a hp hq
  obtain ⟨p,q⟩ := discount_bound hp hq g
  have l := Layer.run (t := rankHeight α) (i := levels g) a p q (hf b p q)
  refine ⟨l.legal,?_⟩
  intro I sub pk ind
  obtain ⟨K,k,c,r,rk⟩ := low_rank b a hp sub pk ind
  have m : PackingGrid.Packed D K := fun i hi j hj => pk i (k hi) j (k hj)
  have size : K.card ≤ 2^levels g := by
    have big := PackingGrid.packing_size K g a.grid
      (fun i hi => a.eligible _ (sub (k hi))) m
    exact big.trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨Y,y,v⟩ := l.works K (k.trans sub) m size r rk
  exact ⟨Y,y,local_price hp hq c v⟩

end GridMW
