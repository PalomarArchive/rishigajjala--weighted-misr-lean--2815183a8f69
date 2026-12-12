module

public import Median.Solution
public import Layer.Cache

@[expose] public section

/-!
# Modified dynamic program with both tables materialized

First replace the layer recursion by a finite table of cavity entries.
Then replace the recurrence over all global boxes by two rows of a
finite table. Each replacement gives the same answer on every input.
-/
open GridMW
open scoped Classical
noncomputable section
namespace MWISR
open OpenInput

def tabulatedLocal : LocalMethod :=
  fun Z D U g J α => Layer.cached ⟨D,U,Z.w,g,J,rankHeight α⟩
    (Short.compute Z (discount α g))

theorem tabulatedLocal_eq : tabulatedLocal = method := by
  funext Z D U g J α
  exact Layer.cached_eq D U Z.w g J (rankHeight α) _

/-- Column two is the exact number of global box updates. -/
def tables (ε : ℝ) (s : Family) (R : Rectangles) (w : Values) : Family × ℕ :=
  let t := positive s w
  if t.Nonempty then
    cachedBoard (innerMenu tabulatedLocal) ε t R w (LineCover.prices t R w)
  else (∅,0)

theorem tableOutput (ε : ℝ) (s : Family) (R : Rectangles) (w : Values) :
    (tables ε s R w).1 = medianAlgorithm ε s R w := by
  unfold tables medianAlgorithm withPrices
  dsimp only
  split
  · rw [tabulatedLocal_eq]
    exact cached_board_eq _ _ _ _ _ _
  · rfl

theorem tableUpdates (ε : ℝ) (s : Family) (R : Rectangles) (w : Values) :
    (tables ε s R w).2 ≤ totalUpdateLimit (tolerance ε) s.card := by
  unfold tables
  dsimp only
  split
  · exact (cached_board_updates _ _ _ _ _ _).trans (limit_mono (Finset.card_filter_le _ _))
  · exact Nat.zero_le _

/-- The input coordinates are used only to rank the endpoints. -/
def tableAlgorithm : Algorithm :=
  fun ε s R w => (tables ε s (widened s R) w).1

/-- The same table method under the interior convention. -/
def interiorTableAlgorithm : Algorithm :=
  fun ε s R w => (tables ε s (shrunk s R) w).1

theorem table_eq : tableAlgorithm = medianRankedAlgorithm := by
  funext ε s R w
  exact tableOutput _ _ _ _

theorem interior_table_eq : interiorTableAlgorithm = medianInteriorAlgorithm := by
  funext ε s R w
  exact tableOutput _ _ _ _

theorem tableCertified : Approximation tableAlgorithm :=
  table_eq.symm ▸ medianRankedCertified

theorem interiorTableCertified : InteriorApproximation interiorTableAlgorithm :=
  interior_table_eq.symm ▸ medianInteriorCertified

def tableEnumeration : Instrumented :=
  fun ε s R w => LineCover.traced ε s (widened s R) w

theorem tableEnumerationCertified : Enumeration tableAlgorithm tableEnumeration := by
  constructor
  · intro ε s R w
    rw [table_eq]
    exact LineCover.returns ε s (widened s R) w
  · intro ε he
    obtain ⟨k,v⟩ := LineCover.polynomial ε he
    exact ⟨k,fun s R w => v s (widened s R) w⟩

theorem tableOrder {s : Family} {R T : Rectangles} (h : SameOrder s R T)
    (ε : ℝ) (w : Values) :
    tableAlgorithm ε s R w = tableAlgorithm ε s T w ∧
    interiorTableAlgorithm ε s R w = interiorTableAlgorithm ε s T w ∧
    tableEnumeration ε s R w = tableEnumeration ε s T w := by
  simp only [tableAlgorithm,interiorTableAlgorithm,tableEnumeration,h.shrunk_eq,h.widened_eq,
    and_self]

end MWISR
