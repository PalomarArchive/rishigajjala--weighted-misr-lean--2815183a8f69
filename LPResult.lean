module

public import RectangleModel
public import MWISR

@[expose] public section

/-! Integrality gap, fractional cover and fractional coloring. -/

open Classical Finset
namespace MWISR

theorem solveWeightedGap : WeightedGap := by
  intro s R c x hc hx
  obtain ⟨u, hu, hdisj, hprofit⟩ := weighted_gap s R c x hc hx.1 hx.2
  exact ⟨u, mem_filter.mpr ⟨mem_powerset.mpr hu, hdisj⟩, hprofit⟩

theorem solveFractionalCover : FractionalCover := fractional_cover

theorem solveFractionalColoring : FractionalColoring := fractional_coloring

end MWISR
