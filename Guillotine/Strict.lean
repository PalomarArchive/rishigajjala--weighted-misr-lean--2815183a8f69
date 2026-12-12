module

public import Guillotine.Results
public import Guillotine.StrictTransport

@[expose] public section

/-!
# Sharpness on closed-disjoint integer packings
-/
noncomputable section
namespace Guillotine
open Finset

theorem ClosedPacking.packing {S : Finset Rect} (p : ClosedPacking S) : Packing S := by
  intro A hA B hB ne
  rcases p A hA B hB ne with h|h|h|h
  · exact .inl (.inl h.le)
  · exact .inl (.inr h.le)
  · exact .inr (.inl h.le)
  · exact .inr (.inr h.le)

open StrictRank in
/-- Perturb every endpoint of one extremal packing. The same relabeling
transports every choice of a separable subfamily and every color cover. -/
theorem strictOptimalLoss : StrictExample best := by
  intro n hn
  obtain ⟨t,S,height,p,c,b,_,col⟩ := optimalLoss n hn
  have closedS := closed p
  have bound : ∀ U ⊆ family S, Sep U → (t+1)*U.card ≤ 16*n := by
    intro U sub tree
    rw [← back_card sub]
    exact b _ (back_sub sub) ((sep_iff sub).mp tree)
  obtain ⟨sub,tree,_⟩ := best_exact (family S) (fun _ => 1)
  exact ⟨t,family S,height,closedS.packing,closedS,grid S,(size S).trans c,
    bound,bound _ sub tree,fun k h => col k ((colors_iff S k).mp h)⟩

end Guillotine
