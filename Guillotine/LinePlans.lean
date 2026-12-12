module

public import Guillotine.LineThree
public import Guillotine.SinglePlans

@[expose] public section

/-!
# Local plans protecting a specified line

Three pieces suffice for an arbitrary row and a horizontal line. For a
singleton, either direction is allowed and the same proof works in both.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical

theorem linePlans : LineTheorem := by
  intro k A C v small t
  let P := Line.crossed C t
  have all := fun i : Fin 3 => Line.part_plan (v.sub (part_sub A P i))
    ((card_le_card (part_sub _ _ _)).trans small) t
    (parts_star v.isFlat (Line.crossed_flat v.sep t) i)
  obtain ⟨X,hX⟩ := Classical.skolem.mp all
  obtain ⟨Y,hY⟩ := Classical.skolem.mp hX
  exact ⟨part A P,X,Y,fun i => ⟨part_sub _ _ _,(hY i).1⟩,
    fun _ ha => part_covers ha P,fun q hq i => (hY i).2 q hq⟩

theorem singlePlans : SingleTheorem := by
  intro A C v small axis t
  cases axis with
  | false =>
    obtain ⟨Y,X,plan,count⟩ := Single.direction Single.swapped v small t
    refine ⟨X,Y,?_,?_⟩
    · exact fun F w g ok => plan F w g fun q hq b hb => (ok q hq b hb).symm
    intro q hq
    obtain ⟨size,hit⟩ := count q hq
    exact ⟨by omega,fun h => (hit h).symm⟩
  | true =>
    obtain ⟨X,Y,plan,count⟩ := Single.direction Single.normal v small t
    exact ⟨X,Y,plan,fun q hq => ⟨(count q hq).1.trans (by decide),(count q hq).2⟩⟩

end Guillotine
