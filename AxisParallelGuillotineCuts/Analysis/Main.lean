module

public import AxisParallelGuillotineCuts.Analysis.Budget
public import AxisParallelGuillotineCuts.Analysis.Construction
public import AxisParallelGuillotineCuts.Analysis.Padding

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section
open Classical Finset Staircase

/-- PAPER: lem:step. The finite packing, the exact number of its rectangles,
and both bounds on its optimum. The upper bound is cross-multiplied by C. -/
theorem amplification (F : Finset Box) (hF : Packing F) (hk : 0 < g F)
    (C : ℕ) (evenC : Even C) (hc : 16 ≤ C) :
    ∃ T : Finset Box, Packing T ∧ T.card = C^(g F)*(2*F.card+g F) ∧
      2*C^(g F)*g F ≤ g T ∧
      C*g T ≤ 2*C^(g F)*g F*C + 8*C^(g F)*g F := by
  classical
  obtain ⟨cp,spec⟩ := build_copies F C hc
  let T := assembled (g F) cp
  have inn : ∀ s, ∀ q ∈ cp s, Within q (host s.1 s.2) := fun s => (spec s).inside
  obtain ⟨pack,sz⟩ := packing_assembled (k := g F) cp inn
    (fun s => (spec s).packing hF) (fun s => (spec s).card_eq)
  refine ⟨T,pack,sz,copies_lower cp (fun s => (spec s).opt_eq) inn,?_⟩
  obtain ⟨S,sub,tree,card⟩ := exists_optimum T
  have cap := assembled_selected_bound C (g F) evenC (by omega) cp S sub tree
    (fun s => saved_in_one_copy F C hc S tree s (cp s) (spec s))
  rw [card] at cap
  have mult := Nat.mul_le_mul_left C cap
  have epow : C^(g F) = C^(g F-1)*C := by
    rw [←Nat.pow_succ]
    congr 1
    omega
  calc C*g T ≤ C*(2*C^(g F)*g F+8*g F*C^(g F-1)) := mult
       _ = 2*C^(g F)*g F*C + 8*C^(g F)*g F := by
         conv_rhs => arg 2; rw [epow]
         ring

theorem geometric_step (F : Finset Box) (hF : Packing F) (hk : 0 < g F) :
    ∃ T : Finset Box, Packing T ∧ Iteration.Step F.card (g F) T.card (g T) := by
  let C := Iteration.parameter F.card
  have evenC : Even C := ⟨16*(F.card+1),by dsimp [C,Iteration.parameter]; ring⟩
  have enough : 16 ≤ C := by dsimp [C,Iteration.parameter]; omega
  obtain ⟨T,ok,sz,lo,hi⟩ := amplification F hF hk C evenC enough
  exact ⟨T,ok,⟨sz,lo,hi⟩⟩

/- This copy omits the concluding natural-logarithm corollary.
The binary-tower statement uses Iteration.iteration_and_padding directly
in Guillotine.Sharp. -/

end
end AxisParallelGuillotineCuts.Guillotine
