module

public import MWISR.Geometry
public import MWISR.Shares
public import MWISR.ChargeSum
public import MWISR.ChargeGlobal
public import MWISR.Average

@[expose] public section

/-! A fractional point of the unit cube with sufficiently large score.
All intermediate geometric and allocation assertions are discharged here. -/
noncomputable section
open Classical Finset
namespace MWISR

/-- Any valid geometric and allocation tables give the advertised score. -/
theorem selected_bound {s : Family} {R : Rectangles} {m : Mass} {c : Values} {L : ℕ}
    (G : GeoCert s R m L) (a : Shares) (ha : SharesOK G a)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hn : Nested s R m c) :
    let z := selectedVector s R c (ticks L) (G.z a)
    (∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) ∧ (∑ i ∈ s, (m i : ℝ)*c i) ≤
      131072 * (4:ℝ)^L * (gain s c z - loss s R c z) := by
  apply average s R m c L (ticks L) _ (G.z a) (tick_range G a ha)
  · unfold gain
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, tick_gain G a ha i hi, mul_comm]
  · exact (Charge.loss_le_total ha hc).trans (Charge.all_charges ha hc hn)
  · simp only [ticks, card_product, card_univ, Fintype.card_bool, card_range]
    ring

theorem sampling : TargetBound := by
  intro s R m c L hc hm hd hn
  obtain ⟨G⟩ := geometry s R m L hm hd
  obtain ⟨a,ha⟩ := shares_exist G
  exact ⟨_,selected_bound G a ha hc hn⟩

end MWISR
