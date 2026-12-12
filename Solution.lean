import Median.Table
import Guillotine.LogBound
import Median.Solution
import Guillotine.Results
import Challenge
import OpenInput.Order
import Rounding.Limits
import Counting.Solution
import WeightBits.Integer
import WeightBits.Coordinates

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
