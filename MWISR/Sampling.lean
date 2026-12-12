import MWISR.Geometry
import MWISR.Shares
import MWISR.ChargeSum
import MWISR.ChargeGlobal
import MWISR.Average

/-! A fractional point of the unit cube with sufficiently large score.
All intermediate geometric and allocation assertions are discharged here. -/
noncomputable section
open Classical Finset
namespace MWISR

theorem sampling : TargetBound := by
  intro s R m c L hc hm hd hn
  obtain ⟨G⟩ := geometry s R m L hm hd
  obtain ⟨a,ha⟩ := shares_exist G
  apply average s R m c L (ticks L) _ (G.z a) (tick_range G a ha)
  · unfold gain
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, tick_gain G a ha i hi, mul_comm]
  · exact (Charge.loss_le_total ha hc).trans (Charge.all_charges ha hc hn)
  · simp only [ticks, card_product, card_univ, Fintype.card_bool, card_range]
    ring

end MWISR
