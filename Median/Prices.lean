module

public import Median.Divide
public import Glue.EndToEnd

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace LineCover

open MWISR

variable {s t u : Family} {R : Rectangles} {w : Values}
  {i j n k : ℕ} {p : Point} {P Q : Point → Prop}

def entries (s : Family) (R : Rectangles) (w : Values) :=
  divide R w (Nat.clog 2 s.card + 1) s

def prices : Engine := fun s R w => pricesOf s R (entries s R w)

theorem spec (s : Family) (R : Rectangles) (w : Values) :
    Spec s R w (Nat.clog 2 s.card + 1) (entries s R w) :=
  divide_ok R w _ ((Nat.le_pow_clog (by decide : 1 < 2) s.card).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

/-- The cost of covering all rectangles by points is bounded by
one packing per depth, with at most one price increment per input. -/
theorem bound (s : Family) (R : Rectangles) (w : Values) :
    (entries s R w).length = s.card ∧
    (∀ u ∈ rows s R, 0 ≤ prices s R w u) ∧
    (∀ i ∈ s, w i ≤ ∑ u ∈ rows s R with i ∈ u, prices s R w u) ∧
    ∃ I ∈ packings s R, (∑ u ∈ rows s R, prices s R w u) ≤
      ((Nat.clog 2 s.card + 1 : ℕ) : ℝ) * ∑ i ∈ I, w i := by
  have c := spec s R w
  refine ⟨c.count,fun _ _ => c.valid.nn _,?_,?_⟩
  · intro i m
    exact (c.cover i m).trans_eq (aggregate_hit c.valid m).symm
  · obtain ⟨I,g,h⟩ := c.cost
    exact ⟨I,g,(aggregate_total c.valid).trans_le h⟩

theorem feasible (_ : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    GridMW.Budget s R w (prices s R w) := by
  obtain ⟨_,p,c,I,g,y⟩ := bound s R w
  refine ⟨p,c,I,g,y.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sum_nonneg (fun _ m => (hw _ (legal_sub g m)).le))

end LineCover
end GridMW

namespace MWISR

/-- The modified guillotine dynamic program using the median lines
of the paper. The grid is computed without an LP primitive. -/
def medianAlgorithm : Algorithm := GridMW.withPrices GridMW.LineCover.prices menu

theorem medianCertified : Approximation medianAlgorithm :=
  GridMW.supplied menu_correct GridMW.LineCover.feasible

end MWISR
