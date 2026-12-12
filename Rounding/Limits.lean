module

public import Rounding.Solution
public import LPShare.Weights
public import LPShare.Cache

@[expose] public section

open Classical Finset
noncomputable section
namespace MWISR

namespace PackingLP
open LPGrid LPShare

variable {s u : Family} {R : Rectangles} {w x : Values} {m : Mass}

lemma pass_limit (s : Family) : passes s ≤ 8*s.card+1 := by
  have k : passes s < 4^passes s := Nat.lt_pow_self (by decide)
  exact k.le.trans (copies_upper s)

lemma samples (s : Family) : (ticks (passes s)).card ≤ 16 * (8*s.card+1) := by
  simp only [ticks,card_product,card_univ,Fintype.card_bool,card_range]
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left 16 (copies_upper s)

lemma precision (s : Family) :
    tickBits (passes s) ≤ 2*(8*s.card+1)*(10+2*(8*s.card+1))+2*(8*s.card+1)+12 := by
  have k : 2^passes s ≤ 8*s.card+1 :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans (copies_upper s)
  have e := pass_limit s
  unfold tickBits shareBits
  rw [pow_succ]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
    (by omega)) _

/-- A joint bound for the number of midpoint tests, side sums, stored
shares, tick scores, endpoint scores and conflict checks, respectively. -/
def count (G : GeoCert u R m (passes s)) :=
  let L := passes s
  2*L * (∑ i ∈ u, (columns u R i).card)
    + 2*(u ×ˢ (scales L ×ˢ grid u R)).card
    + (stored G).card + (ticks L).card + 2*u.card + u.card^2

def countBound (n : ℕ) :=
  let k := 8*n+1
  2*k*n^2 + 2*((k+1)*n^3) + 2*(k+1)*n + 16*k + 2*n + n^2

lemma count_bound (G : GeoCert u R m (passes s)) (sub : u ⊆ s) :
    count G ≤ countBound s.card := by
  have a := pass_limit s
  have b := card_le_card sub
  have r := midpoint_budget u R (passes s)
  have t := removal_tests u R (passes s)
  have z := stored_card G
  have p := samples s
  unfold count countBound
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (r.trans ?_) (Nat.mul_le_mul_left 2 (t.trans ?_))) (z.trans ?_))
    p) (Nat.mul_le_mul_left 2 b)) (Nat.pow_le_pow_left b _)
  all_goals gcongr

theorem solve_count (hx : Feas s R x) :
    count (s := s) (tables LPGrid.cert hx) ≤ countBound s.card :=
  count_bound _ (filter_subset _ _)

/-- Exact comparison data for every partially rounded solution. -/
theorem score_precision (E : Encoding u w) (G : GeoCert u R m (passes s))
    (l : List ℕ) :
    let z := Extraction.fixList u R w
      (selectedVector u R w (ticks (passes s)) (G.z (allocate G))) l
    let b := tickBits (passes s)
    ∃ p q : ℕ, p ≤ u.card * 2^(E.bits + 2*b) ∧ q ≤ u.card^2 * 2^(E.bits + 2*b) ∧
      (E.factor : ℝ) * (gain u w z - loss u R w z) =
        ((p : ℝ) - (q : ℝ)) / 2^(2*b) :=
  E.score R (rounding_bounded G w l)

end PackingLP

end MWISR
