module

public import Sweep.Model
public import Net.Graph

@[expose] public section

/-! A balanced separator specified by a short list of boxes from the endpoint grid. -/
open Classical Finset CutCount Bands
noncomputable section
namespace Short

abbrev Ids := Finset ℕ
abbrev Rect := ℕ → Box

def Survives (D : Finset Box) (R : Box) :=
  ∀ T ∈ D, R.meets T → R.within T

structure Witness (gx gy : Finset ℝ) (Q : Box) (O P : Ids) (R : Rect) (w : ℕ → ℝ)
    (q size : ℕ) (D : Finset Box) : Prop where
  small : D.card ≤ size
  onGrid : ∀ T ∈ D, T.within Q ∧ OnGrid gx gy T
  intact : ∀ i ∈ P, Survives D (R i)
  cheap : (q:ℝ) * (∑ i ∈ O with ¬Survives D (R i), w i) ≤ ∑ i ∈ O, w i
  balanced : ∀ C : Ids, (∀ i ∈ C, (R i).within Q ∧ Survives D (R i)) →
    Net.Connected (fun i j => (R i).meets (R j)) C → 3 * (C ∩ O).card ≤ 2 * O.card

def SeparatorTheorem : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (gx gy : Finset ℝ) (Q : Box) (O P : Ids) (R : Rect) (w : ℕ → ℝ)
      (rank : Span → ℕ) (q h : ℕ),
      OnGrid gx gy Q → gx.card^2 * gy.card^2 ≤ 2^h → 2 ≤ q →
      2 ≤ O.card → (∀ i ∈ O, 0 < w i) → Disjoint O P →
      (∀ i ∈ O ∪ P, (R i).within Q ∧ OnGrid gx gy (R i)) →
      (∀ i ∈ O ∪ P, ∀ j ∈ O ∪ P, (R i).meets (R j) → i = j) →
      Sweep.Laminar d rank (P.image R) →
      ∃ D, Witness gx gy Q O P R w q (K * q * (h+1)) D

end Short
