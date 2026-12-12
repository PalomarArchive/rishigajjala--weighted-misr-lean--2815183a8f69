import Markers.Guarantee
import Glue.Local
import Inner.Solution
import Small.Solution

/-!
# Approximation for arbitrary nonnegative weights

The algorithm is specified by the construction below, including its
tables, finite searches, and the LP primitive. The proof holds for any
optimal LP prices. Only the analysis is allowed to choose a comparison
packing or use a good separator, ranking, or partition.
-/
noncomputable section
open GridMW
namespace MWISR

def method : GridMW.LocalMethod := layers Short.compute
def menu : GridMW.Menu := innerMenu method

theorem method_correct : LocalTheorem method :=
  local_correct (fun b hp hq => Short.run b hp hq)

theorem menu_correct : MenuCorrect menu :=
  GridMW.menu_correct _ method_correct

def algorithm : Algorithm := runAll menu

/-- The algorithm returns a legal packing of weight at least OPT/(2+ε). -/
theorem certified : Approximation algorithm := guarantee menu_correct

end MWISR
