module

public import Median.Prices
public import WeightBits.Greedy
public import WeightBits.Integer

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace LineCover

open MWISR

variable {s t u : Family} {R : Rectangles} {w : Values}
  {i j n k : ℕ} {p : Point} {P Q : Point → Prop}

open WeightBits MWISR.LPShare

theorem line_scaled (E : Encoding s w) (R : Rectangles) (x : ℝ) (n : ℕ)
    (sub : t ⊆ s) : OnScale E (line R w x n t) := by
  induction n generalizing t with
  | zero => exact OnScale.nil _
  | succ n ih =>
    rw [line]
    split
    next ne =>
      have u := ih (Subset.trans (erase_subset (bottom R t) t) sub)
      exact u.cons (sub (lowest R ne).1) _ _
    · exact OnScale.nil _

theorem divide_scaled (E : Encoding s w) (R : Rectangles) (n : ℕ)
    (sub : t ⊆ s) : OnScale E (divide R w n t) := by
  induction n generalizing t with
  | zero => exact OnScale.nil _
  | succ n ih =>
    rw [divide]
    split
    · let x := medianX t R
      have l : west t R x ⊆ s := Subset.trans (filter_subset _ _) sub
      have r : east t R x ⊆ s := Subset.trans (filter_subset _ _) sub
      have m : mid t R x ⊆ s := Subset.trans (filter_subset _ _) sub
      exact (line_scaled E R x _ m).append ((ih l).append (ih r))
    · exact OnScale.nil _

theorem scaled (E : Encoding s w) (R : Rectangles) :
    OnScale E (entries s R w) := divide_scaled E R _ Subset.rfl

theorem bit_bound (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (s : IDSet) (R : Rectangles) (w : Values) (E : Encoding s w),
      (positive s w).Nonempty → ∃ d : ℕ, d+1 ≤ (s.card+E.bits+2)^k ∧
        Covered (build (positive s w) R w (prices (positive s w) R w)
          (parameters (tolerance ε) (positive s w).card)) d := by
  obtain ⟨k,hk⟩ := greedy_polynomial ε he
  refine ⟨k,?_⟩
  intro s R w E ne
  let t := positive s w
  have sub : t ⊆ s := filter_subset _ _
  let J := WeightBits.restrict E sub
  have c := spec t R w
  obtain ⟨d,g,h⟩ := hk t R w J _ ne (fun _ m => (mem_filter.mp m).2)
    c.valid c.cover (scaled J R) c.count.le
  refine ⟨d,g.trans (Nat.pow_le_pow_left ?_ _),h⟩
  exact Nat.add_le_add_right (Nat.add_le_add (card_le_card sub) (restrict_bits _ sub)) _

end LineCover

end GridMW
