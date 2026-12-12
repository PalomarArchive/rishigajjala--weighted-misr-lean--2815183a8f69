module

public import Rounding.Counters
public import Upper.Trace

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Points

/-- Count the evaluations of clique scores in the initial search,
then the enumerations in the same cached packing algorithm. -/
def traced (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :=
  let t := positive s w
  if t.Nonempty then
    let A := build t R w (prices t R w) (parameters (tolerance ε) t.card)
    let u := Growth.Trace.solve A
    (u.1,12*t.card^3*(rows t R).card + u.2)
  else (∅,0)

theorem returns (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :
    (traced ε s R w).1 = MWISR.integerGridAlgorithm ε s R w := by
  unfold traced MWISR.integerGridAlgorithm withPrices
  dsimp only
  split
  · rw [Growth.Trace.solve_eq]
    exact cached_board_eq _ _ _ _ _ _
  · rfl

open Growth in
theorem polynomial (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values),
      (traced ε s R w).2 ≤ (s.card + 2)^k := by
  let n : ℕ → ℕ := id
  have x := Growth.refl n
  have y := (Growth.const n 12).mul (x.pow 3)
  obtain ⟨k,hk⟩ := (y.mul (x.pow 2)).add ((x.pow 2).add (full_poly n (tolerance ε)))
  refine ⟨k,?_⟩
  intro s R w
  unfold traced
  dsimp only
  split
  next ne =>
    let t := positive s w
    let a := parameters (tolerance ε) t.card
    let π := prices t R w
    let A := build t R w π a
    obtain ⟨hp,hq,_⟩ := choose_tolerance he
    have hw : ∀ i ∈ t, 0 < w i := fun _ m => (mem_filter.mp m).2
    have d : Budget t R w π := feasible ne hw
    have v : A.Valid := build_valid_prices (scale_valid _ hp hq.le) hw d.nonneg d.cover
    obtain ⟨l,r⟩ := limited t R w π a
    have size : t.card ≤ s.card := card_filter_le _ _
    rw [Trace.solve_eq]
    have y := Nat.mul_le_mul_left (12*t.card^3) (rows_card t R)
    exact (Nat.add_le_add y (Nat.add_le_add l.atoms (both_cap v l r))).trans
      ((hk t.card).trans (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) k))
  next => exact Nat.zero_le _

end Points

end GridMW
