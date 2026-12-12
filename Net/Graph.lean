module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Finite contact graphs

A connected set has no nonconstant predicate that is constant across edges.
Loops do not affect this definition. The ranking convention puts the root
at rank zero.
-/
open Finset
namespace Net

abbrev Graph := ℕ → ℕ → Prop

def Connected (E : Graph) (S : Finset ℕ) : Prop :=
  ∀ f : ℕ → Prop, (∀ x ∈ S, ∀ y ∈ S, E x y → (f x ↔ f y)) →
    ∀ x ∈ S, ∀ y ∈ S, f x ↔ f y

def Ranking (E : Graph) (S : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ i ∈ S, r i < t) ∧
  ∀ C ⊆ S, C.Nonempty → Connected E C →
    ∃ x ∈ C, ∀ y ∈ C, y ≠ x → r x < r y

abbrev Ends := ℕ → Bool → ℤ

def Touch (L R : Ends) (i j : ℕ) : Prop :=
  ∀ a, L i a ≤ R j a ∧ L j a ≤ R i a

def Rectangles (S : Finset ℕ) (L R : Ends) : Prop :=
  (∀ i ∈ S, ∀ a, L i a < R i a) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    ¬ (∀ a, L i a < R j a ∧ L j a < R i a)

def Independent (E : Graph) (P : Finset ℕ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ¬ E i j

/-- Uniform protected deletion. The height depends only on the loss parameter. -/
def RectDelete : Prop :=
  ∀ σ : ℝ, 0 < σ → ∃ t : ℕ,
    ∀ (S P : Finset ℕ) (L R : Ends) (w : ℕ → ℝ),
    Rectangles S L R → P ⊆ S → Independent (Touch L R) P →
    (∀ i ∈ S \ P, 0 ≤ w i) →
    ∃ D ⊆ S \ P, (∑ i ∈ D, w i) ≤ σ * ∑ i ∈ S \ P, w i ∧
      ∃ r, Ranking (Touch L R) (S \ D) r t

/-- A separator whose size does not depend on the weight distribution. -/
def RectSep : Prop :=
  ∀ (S : Finset ℕ) (L R : Ends) (w : ℕ → ℝ),
    Rectangles S L R → (∀ i ∈ S, 0 ≤ w i) →
    ∃ D ⊆ S, D.card ≤ 512 * (Nat.sqrt S.card + 1) ∧
      ∀ C ⊆ S \ D, Connected (Touch L R) C →
        2 * (∑ i ∈ C, w i) ≤ ∑ i ∈ S, w i

end Net
