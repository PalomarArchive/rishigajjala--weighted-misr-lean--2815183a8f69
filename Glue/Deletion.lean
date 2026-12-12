module

public import Inner.Model
public import Library.Grid
public import Net.Solution
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-! The deletion argument is used only to prove that a good ranking exists.
The algorithm needs just the upper bound on its height, given explicitly. -/

open PackingGrid

def divisor (α : ℝ) := ⌈770/(α/2)⌉₊ + 1
def rankHeight (α : ℝ) := Net.height 128 (divisor α)

variable {Z : Short.Problem} {D : PackingGrid.Plane} {U I : IDSet}
  {rank : CutCount.Span → ℕ} {g J : ℕ} {α : ℝ}

lemma divisor_ok (hp : 0 < α) :
    2 * ((3*128+1 : ℕ) : ℝ) ≤ (divisor α:ℝ)*(α/2) := by
  rw [show 2 * ((3*128+1 : ℕ) : ℝ) = 770 by norm_num]
  exact (div_le_iff₀ (half_pos hp)).mp (Nat.ceil_le.mp (Nat.le_succ _))

lemma grid_rectangles (a : Layer.Input D U Z.w g J)
    (sub : I ⊆ U) (p : Packed D I) : Net.Rectangles I (left D) (right D) :=
  ⟨fun _ hi => size_pos (a.eligible _ (sub hi)),
    fun i hi j hj n h => p i hi j hj n (meet_of_overlap h)⟩

lemma discard_price {X : IDSet} {w : Layer.Profits}
    (h : X ⊆ I) (k : (∑ i ∈ X, (w false i:ℝ)) ≤
      (α/2) * ∑ i ∈ I, (w false i:ℝ)) :
    (1-α/2) * (Layer.total w false I:ℝ) ≤ (Layer.total w false (I \ X):ℝ) := by
  simp only [Layer.total,Nat.cast_sum,sum_sdiff_eq_sub h]
  linarith

theorem low_rank (b : Short.Valid Z D U rank) (a : Layer.Input D U Z.w g J)
    (hp : 0 < α) (sub : I ⊆ U) (p : Packed D I)
    (ind : Net.Independent (Contact D) (I ∩ Z.prot)) :
    ∃ K ⊆ I, Layer.preserves Z.w (1-α/2) I K ∧
      ∃ r, Net.Ranking (Contact D) K r (rankHeight α) := by
  obtain ⟨H,o,j,order⟩ := Net.Grid.rectangleOrder (grid_rectangles a sub p)
  have ind' : Net.Independent (Net.Touch (left D) (right D)) (I ∩ Z.prot) := ind
  let w := fun i => (Z.w false i:ℝ)
  have nw (i : ℕ) : 0 ≤ w i := Nat.cast_nonneg _
  obtain ⟨X,hx,cost,r,rk⟩ := order.sigma ind' (fun _ _ h => h.symm) w
    (fun i _ => nw i) (show 0 < divisor α from Nat.succ_pos _) (divisor_ok hp)
  have h := hx.trans sdiff_subset
  refine ⟨I \ X,sdiff_subset,⟨discard_price h ?_,?_⟩,r,rk⟩
  · apply cost.trans
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => nw i)) (half_pos hp).le
  · apply le_of_eq
    unfold Layer.total
    symm
    refine sum_subset sdiff_subset ?_
    intro i mi n
    have mx : i ∈ X := by_contra fun h => n (mem_sdiff.mpr ⟨mi,h⟩)
    exact (b.weights i (sub mi)).2 (fun m =>
      (mem_sdiff.mp (hx mx)).2 (mem_inter.mpr ⟨mi,m⟩))

end GridMW
