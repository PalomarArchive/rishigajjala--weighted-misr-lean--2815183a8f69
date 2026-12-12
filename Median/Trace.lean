module

public import Median.Prices
public import Upper.Trace

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace LineCover

open MWISR

variable {s t u : Family} {R : Rectangles} {w : Values}
  {i j n k : ℕ} {p : Point} {P Q : Point → Prop}

/-- Number of recursive calls of divide, including empty leaves. -/
def nodes (R : Rectangles) : ℕ → Family → ℕ
  | 0,_ => 1
  | n+1,s =>
    if s.Nonempty then
      let x := medianX s R
      1 + nodes R n (west s R x) + nodes R n (east s R x)
    else 1

theorem node_bound (R : Rectangles) (n : ℕ) (s : Family) :
    nodes R n s ≤ 2*s.card+1 := by
  induction n generalizing s with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes]
    by_cases ne : s.Nonempty
    · let x := medianX s R
      obtain ⟨i,m,h⟩ := (picked R ne).chosen
      have pos : 0 < (mid s R x).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨m,h.le,h.ge.trans (R i).X.good⟩⟩
      rw [ite_eq_left ne]
      change 1 + nodes R n (west s R x) + nodes R n (east s R x) ≤ _
      have u := sizes s R x
      have v := ih (west s R x)
      have z := ih (east s R x)
      omega
    · rw [ite_eq_right ne]
      omega

/-- Count the calls in the initial division, the price increments,
and all the enumerations in the cached packing algorithm. -/
def traced (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :=
  let t := positive s w
  if t.Nonempty then
    let A := build t R w (prices t R w) (parameters (tolerance ε) t.card)
    let u := Growth.Trace.solve A
    (u.1,(nodes R (Nat.clog 2 t.card + 1) t + (entries t R w).length) + u.2)
  else (∅,0)

theorem returns (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :
    (traced ε s R w).1 = MWISR.medianAlgorithm ε s R w := by
  unfold traced MWISR.medianAlgorithm withPrices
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
  have y := (((Growth.const n 2).mul x).add (Growth.const n 1)).add x
  obtain ⟨k,hk⟩ := y.add ((x.pow 2).add (full_poly n (tolerance ε)))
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
    have y := Nat.add_le_add (node_bound R (Nat.clog 2 t.card + 1) t) (spec t R w).count.le
    exact (Nat.add_le_add y (Nat.add_le_add l.atoms (both_cap v l r))).trans
      ((hk t.card).trans (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) k))
  next => exact Nat.zero_le _

end LineCover

end GridMW
