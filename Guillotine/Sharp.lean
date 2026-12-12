module

public import GuillotineStatement
public import Guillotine.SharpBridge
public import AxisParallelGuillotineCuts.Analysis.Main

@[expose] public section

/-!
# The matching lower bound at every positive input size

Use the binary iteration lemma from the lower-bound construction before its
optional conversion to natural logarithms. Its tower starts at one, exactly
as in the upper bound. The same example works for every tower threshold.
-/
namespace Guillotine
open Finset

namespace SharpBridge
open AxisParallelGuillotineCuts.Guillotine
  (Box g singleton_seed geometric_step geometric_padding g_le_card)
open AxisParallelGuillotineCuts.Guillotine.Iteration
  (logStar_le_iff iteration_and_padding)

/-- Apply the abstract iteration to the subtype of geometrically valid packings. -/
theorem examples (n : ℕ) (hn : 0 < n) :
    ∃ F : Finset Box, AxisParallelGuillotineCuts.Guillotine.Packing F ∧ F.card = n ∧
      (1 + AxisParallelGuillotineCuts.Guillotine.Iteration.logStar n) * g F ≤ 16*n := by
  let P := {F : Finset Box // AxisParallelGuillotineCuts.Guillotine.Packing F}
  let size (F : P) := F.val.card
  let rank (F : P) := g F.val
  obtain ⟨F₀,p₀,c₀,g₀⟩ := singleton_seed
  have allSizes := (iteration_and_padding size rank (⟨F₀,p₀⟩ : P) c₀ g₀
    (fun F => g_le_card F.val)
    (fun F pos => by
      obtain ⟨T,p,h⟩ := geometric_step F.val F.property pos
      exact ⟨⟨T,p⟩,h⟩)
    (fun F m pos h => by
      obtain ⟨T,p,c,b⟩ := geometric_padding F.property pos m h
      exact ⟨⟨T,p⟩,c,b⟩)).2
  obtain ⟨T,c,b⟩ := allSizes n hn
  exact ⟨T.val,T.property,c,b⟩

theorem threshold {n t : ℕ} (h : tower t < n) : t + 2 ≤ 1 + AxisParallelGuillotineCuts.Guillotine.Iteration.logStar n := by
  have eq : AxisParallelGuillotineCuts.Guillotine.Iteration.tower t = tower t := by
    clear h
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun a : ℕ => 2^a) ih
  have lt : t < AxisParallelGuillotineCuts.Guillotine.Iteration.logStar n := Nat.lt_of_not_ge fun le =>
    h.not_ge (eq ▸ logStar_le_iff.mp le)
  omega

end SharpBridge

/-- The quantitative form, including the constant and the extra unit in
the coefficient from passing a strict tower threshold. -/
theorem sharpAtSize (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset Rect, Packing S ∧ S.card = n ∧
      ∀ T ⊆ S, Sep T → ∀ t : ℕ, tower t < n → (t+2)*T.card ≤ 16*n := by
  obtain ⟨F,p,c,b⟩ := SharpBridge.examples n hn
  refine ⟨F.image SharpBridge.view, SharpBridge.packed p,
    (card_image_of_injective _ SharpBridge.view.injective).trans c, ?_⟩
  intro T sub sep t ht
  exact (Nat.mul_le_mul (SharpBridge.threshold ht) (SharpBridge.size_le sub sep)).trans b

theorem sharp : Sharpness := by
  refine ⟨16, by decide, ?_⟩
  intro n hn
  obtain ⟨S,p,c,b⟩ := sharpAtSize n hn
  refine ⟨S,p,c,?_⟩
  intro T sub sep t ht
  exact (Nat.mul_le_mul_right _ (Nat.le_succ (t+1))).trans (b T sub sep t ht)

/-- Even a cover, whose color classes may overlap, needs this many colors. -/
theorem sharpColors (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset Rect, Packing S ∧ S.card = n ∧
      ∀ k : ℕ, Colorable k S → ∀ t : ℕ, tower t < n → t+2 ≤ 16*k := by
  obtain ⟨S,p,c,b⟩ := sharpAtSize n hn
  refine ⟨S,p,c,?_⟩
  rintro k ⟨parts,hparts,hcover⟩ t ht
  have cover : S ⊆ univ.biUnion parts := by
    intro A hA
    obtain ⟨i,hi⟩ := hcover A hA
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have total : n ≤ ∑ i, (parts i).card := c ▸ (card_le_card cover).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    (t+2)*n ≤ (t+2) * ∑ i, (parts i).card := Nat.mul_le_mul_left _ total
    _ = ∑ i, (t+2)*(parts i).card := mul_sum ..
    _ ≤ ∑ _i : Fin k, 16*n :=
      sum_le_sum fun i _ => b _ (hparts i).1 (hparts i).2 _ ht
    _ = 16*k*n := by simp [Nat.mul_left_comm, Nat.mul_assoc]

end Guillotine
