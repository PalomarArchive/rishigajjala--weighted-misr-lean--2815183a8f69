module

public import Counting.Cover
public import Glue.EndToEnd

@[expose] public section

open Classical Finset
noncomputable section
namespace MWISR

/-- An alternative algorithm with the same approximation guarantee.
Its choice of point prices uses only comparisons with multiples of
input weights and at most 12 n³ integer-score selections. -/
def integerGridAlgorithm : Algorithm :=
  GridMW.withPrices GridMW.Points.prices menu

theorem integerGridCertified : Approximation integerGridAlgorithm :=
  GridMW.supplied menu_correct GridMW.Points.feasible

end MWISR
