module

public import Guillotine.ClosedExact
public import Guillotine.Results

@[expose] public section

/-!
# The weighted guarantee for labelled closed rectangles

The same computed answer competes with every packing contained in
the input. The iterated logarithm depends on the cardinality of that
comparison packing, even if the whole input is much larger.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
open MWISR

open ClosedGrid

theorem closedRatioCertified : ClosedRatio closedBest := by
  obtain ⟨C,hC,g⟩ := ratioCertified
  refine ⟨C,hC,?_⟩
  intro s R w hw
  obtain ⟨m,h,_⟩ := closedBestCertified s R w
  refine ⟨m,h,?_⟩
  intro P hp t size
  have sub := mem_powerset.mp (mem_filter.mp hp).1
  obtain ⟨a,_,r⟩ := g t (input s R) (price s R w) (price_nonneg R hw)
  rw [closedBest,decode_weight w a]
  exact (image_weight w hp).trans
    (r _ (image_sub R sub) (image_packing hp) (card_image_le.trans size))

/-- Use the least admissible tower height separately for each comparison
packing, with one constant independent of the input and the weights. -/
theorem closedHeightCertified :
    ∃ C : ℕ, 0 < C ∧ ∀ (s : Family) (R : Rectangles) (w : Values),
      (∀ i ∈ s, 0 ≤ w i) →
      closedBest s R w ∈ packings s R ∧ ClosedSep R (closedBest s R w) ∧
      ∀ P ∈ packings s R, ∃ t, Height P.card t ∧
        (∑ i ∈ P, w i) ≤ (↑(C * (t+1)) : ℝ) * ∑ i ∈ closedBest s R w, w i := by
  obtain ⟨C,hC,g⟩ := closedRatioCertified
  refine ⟨C,hC,?_⟩
  intro s R w hw
  obtain ⟨p,e,r⟩ := g s R w hw
  refine ⟨p,e,?_⟩
  intro P hp
  obtain ⟨t,h⟩ := height_exists P.card
  exact ⟨t,h,r P hp t h.1⟩

end Guillotine
