module

public import Median.Table
public import Guillotine.LogBound
public import Median.Solution
public import Guillotine.Results
public import RectangleModel
public import OpenInput.Order
public import Rounding.Limits
public import Counting.Solution
public import WeightBits.Integer
public import WeightBits.Coordinates

@[expose] public section

/-! End-to-end arithmetic checks use rational encodings only where
bit lengths are at issue. All approximation guarantees are over ℝ. -/
namespace MWISR

theorem enumerationCertified : Enumeration algorithm Growth.traced :=
  ⟨fun ε s R w => congrArg Prod.fst (Growth.traced_eq ε s R w),
   Growth.traced_polynomial⟩

theorem integerEnumerationCertified :
    Enumeration integerGridAlgorithm GridMW.Points.traced :=
  ⟨GridMW.Points.returns,GridMW.Points.polynomial⟩

end MWISR
