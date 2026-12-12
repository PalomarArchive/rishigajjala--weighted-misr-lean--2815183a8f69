module

public import MWISR.ChargeDefs

@[expose] public section

/-! The charges to a fixed source. Its boundary has only six relevant
points. For rectangles in its interior, the support restriction embodied
in Nested is used instead. -/
noncomputable section
open Classical Finset
namespace MWISR.Charge
open ShareProof
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {c : Values}
variable {W w i j : ℕ} {e : Bool}
variable (ha : SharesOK G a) (hc : ∀ i ∈ s, 0 ≤ c i)

def row (G : GeoCert s R m L) (W i : ℕ) (y : ℝ) (j : ℕ) : ℝ :=
  cost G W i ((R i).X.lo,y) j + cost G W i ((R i).X.hi,y) j

lemma row_nn (G : GeoCert s R m L) (W i : ℕ) (y : ℝ) (j : ℕ) : 0 ≤ row G W i y j :=
  add_nonneg (cost_nn ..) (cost_nn ..)

lemma hits_row {y : ℝ} (hw : Window G W i j)
    (hx : (R i).X.EndIn (R j).X) (hy : (R j).Y.Hit y) : (m j : ℝ) ≤ row G W i y j := by
  unfold row
  rcases hx with hx|hx
  · have h : (R j).Hit ((R i).X.lo,y) := ⟨hx,hy⟩
    exact le_add_of_le_of_nonneg (by simp [cost, hw, h]) (cost_nn ..)
  · have h : (R j).Hit ((R i).X.hi,y) := ⟨hx,hy⟩
    exact le_add_of_nonneg_of_le (cost_nn ..) (by simp [cost, hw, h])

lemma row_sum (G : GeoCert s R m L) (hW : W ∈ scales L) (i : ℕ) (y : ℝ) :
    (∑ j ∈ s, row G W i y j) ≤ 128 * (W : ℝ) := by
  simp only [row, sum_add_distrib]
  linarith [cost_bound G hW i ((R i).X.lo,y), cost_bound G hW i ((R i).X.hi,y)]

lemma boundary_mass (G : GeoCert s R m L) (hW : W ∈ scales L) (i : ℕ) :
    (∑ j ∈ s with Window G W i j ∧ boundary G i j, (m j : ℝ)) ≤ 384 * (W : ℝ) := by
  rw [sum_filter]
  refine le_trans (b := ∑ j ∈ s, (row G W i (R i).Y.lo j + row G W i (R i).Y.hi j +
    row G W i (G.mark i) j)) (sum_le_sum fun j _ => ?_) ?_
  · split
    case isFalse => exact add_nonneg (add_nonneg (row_nn ..) (row_nn ..)) (row_nn ..)
    case isTrue h =>
      obtain ⟨hw, hb⟩ := h
      rcases hb with ⟨hx,hy|hy⟩|⟨hx,hy⟩
      · exact le_add_of_le_of_nonneg
          (le_add_of_le_of_nonneg (hits_row hw hx hy) (row_nn ..)) (row_nn ..)
      · exact le_add_of_le_of_nonneg
          (le_add_of_nonneg_of_le (row_nn ..) (hits_row hw hx hy)) (row_nn ..)
      · exact le_add_of_nonneg_of_le (add_nonneg (row_nn ..) (row_nn ..)) (hits_row hw hx hy)
  · simp only [sum_add_distrib]
    linarith [row_sum G hW i (R i).Y.lo, row_sum G hW i (R i).Y.hi, row_sum G hW i (G.mark i)]

lemma inside_profit (G : GeoCert s R m L) (hn : Nested s R m c) (hW : W ∈ scales L)
    (hi : i ∈ s) :
    (∑ j ∈ s with Window G W i j ∧ (R j).Inside (R i), (m j : ℝ) * c j) ≤
        64 * (W : ℝ) * c i := by
  have hd : DepthAtMost (s.filter (fun j => Window G W i j ∧ (R j).Inside (R i))) R m (64*W) := by
    intro p
    refine le_trans (sum_le_sum_of_subset ?_) (G.depth W hW (G.label i - W) p)
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    obtain ⟨hj,⟨hr,h1,h2⟩,_⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hr,h1,h2,hp⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    hn i hi _ (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2.2) _ hd

include hc in
lemma outer_bound (G : GeoCert s R m L) (hn : Nested s R m c) (hW : W ∈ scales L)
    (hi : i ∈ s) : (∑ j ∈ s, outer G c W i j * m j) ≤ 448 * (W : ℝ) * c i := by
  simp only [outer, add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter]
  simp only [mul_comm (c _), ← sum_mul]
  have h := mul_le_mul_of_nonneg_right (boundary_mass G hW i) (hc i hi)
  linarith [inside_profit G hn hW hi]

end MWISR.Charge
