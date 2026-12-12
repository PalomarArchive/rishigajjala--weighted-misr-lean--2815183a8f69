module

public import Global.Model

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-- One call on a box of mass above the threshold. -/
structure BigCut where
  children : Finset Box
  loss : IDSet
  support : Finset HSupport

structure BigCut.Valid (A : Board) (F : IDSet) (Q : Box) (U : IDSet) (T : BigCut) : Prop where
  pieces : Pieces Q T.children
  four : T.children.card ≤ 4
  grid : ∀ P ∈ T.children, A.grid P
  halves : ∀ P ∈ T.children, 2 * (A.slice U P).card ≤ U.card
  sub : T.loss ⊆ U
  cheap : A.W T.loss ≤ (2 / A.scale.L) * A.W U
  profile : ∀ p ∈ T.support, Profile A.scale.L F A.rect A.w p ∧ p.box.within Q
  count : T.support.card ≤ 1
  price : (∑ p ∈ T.support, p.cap) ≤ A.cloud.mass Q / A.scale.Γ
  cover : ∀ i ∈ U, (∃ P ∈ T.children, (A.rect i).within P) ∨
    i ∈ T.loss ∨ Mark T.support (A.rect i) (A.w i)

def BigTheorem : Prop :=
  ∀ {A : Board} {B : Trial} {F : IDSet} {j r : ℕ} {Q : Box} {U : IDSet},
    A.Valid → B.Valid A → A.Packing F A.outer → Call A B F j r Q U →
    (B.current j U).Nonempty → ¬Small A B j Q →
    ∃ T, BigCut.Valid A F Q U T

end GridMW
