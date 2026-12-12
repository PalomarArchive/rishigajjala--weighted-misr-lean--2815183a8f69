module

public import GuillotineStatement
public import Guillotine.DPOptimal

@[expose] public section

/-!
# Maximum-weight guillotine-separable subfamily

The input need not be a packing. The algorithm reads the root of
the finite table specified in DPTable. It works even for signed
weights, since the empty answer is always an option.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false

open GridDP

/-- Read the best answer on the full input sheet. -/
def best (S : Finset Rect) (w : Rect → ℝ) : Finset Rect :=
  answer S w (root S)

theorem best_exact (S : Finset Rect) (w : Rect → ℝ) :
    best S w ⊆ S ∧ Sep (best S w) ∧
    ∀ T ⊆ S, Sep T → (∑ a ∈ T, w a) ≤ ∑ a ∈ best S w, w a := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    rw [best,root_empty]
    refine ⟨Subset.rfl,Sep.empty,?_⟩
    intro T sub _
    rw [subset_empty.mp sub]
  have g := root_mem h
  obtain ⟨mem,sep⟩ := answer_valid w g
  rw [root_allowed] at mem
  refine ⟨mem,sep,?_⟩
  intro T sub legal
  exact optimal S w legal _ g (by rwa [root_allowed])

theorem bestCertified : GuillDP best := fun S w _ => best_exact S w

/-- The coloring guarantee applies to any comparison packing in the input,
including a maximum-weight packing with at most the indicated cardinality. -/
theorem bestRatio (h : WeightTheorem) : GuillRatio best := by
  obtain ⟨C,hC,g⟩ := h
  refine ⟨C,hC,?_⟩
  intro t S w hw
  obtain ⟨sub,sep,opt⟩ := bestCertified S w hw
  refine ⟨sub,sep,?_⟩
  intro P p pk size
  obtain ⟨T,u,v,r⟩ := g t P pk size w (fun a ha => hw a (p ha))
  exact r.trans (mul_le_mul_of_nonneg_left (opt T (u.trans p) v) (Nat.cast_nonneg _))

end Guillotine
