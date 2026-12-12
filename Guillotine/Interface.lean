module

public import Guillotine.Stars

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

def Rect.turn (Q : Rect) : Rect := ⟨Q.y,Q.x⟩

@[simp] lemma Rect.turn_turn (Q : Rect) : Q.turn.turn = Q := rfl

/-- One tree of horizontal rows. An empty row at the top allows
any forest whose root boxes are separable. -/
inductive Rows (k : ℕ) : Finset Rect → Prop
  | node {A C : Finset Rect} {F : Rect → Finset Rect}
      (v : Local A C) (small : A.card ≤ k) (w : Stored C F)
      (children : ∀ q ∈ C, Rows k (F q)) : Rows k (A ∪ C.biUnion F)

def ForestTheorem : Prop :=
  ∀ S : Finset Rect, Packing S → ∃ f : Fin 4 → Finset Rect,
    (∀ i, f i ⊆ S ∧ (Rows S.card (f i) ∨ Rows S.card ((f i).image Rect.turn))) ∧
    ∀ a ∈ S, ∃ i, a ∈ f i

abbrev Cuts := Rect → Finset ℝ
def Avoid (I : Iv) (D : Finset ℝ) : Prop := ∀ x ∈ D, ¬I.Hit x

/-- A plan records the vertical and horizontal coordinates at each
child. It works for every choice of separable fillings avoiding them. -/
def Plan (A C : Finset Rect) (X Y : Cuts) : Prop :=
  ∀ F : Rect → Finset Rect, Stored C F → (∀ q ∈ C, Sep (F q)) →
    (∀ q ∈ C, ∀ a ∈ F q, Avoid a.x (X q) ∧ Avoid a.y (Y q)) →
    Sep (A ∪ C.biUnion F)

def hgt (k : ℕ) := (2*k).size
def width (k : ℕ) := 20 * (hgt k + 1)

def LineTheorem : Prop :=
  ∀ {k : ℕ} {A C : Finset Rect}, Local A C → A.card ≤ k → ∀ t : ℝ,
    ∃ (U : Fin 3 → Finset Rect) (X Y : Fin 3 → Cuts),
      (∀ i, U i ⊆ A ∧ Plan (U i) C (X i) (Y i)) ∧ (∀ a ∈ A, ∃ i, a ∈ U i) ∧
      ∀ q ∈ C, ∀ i, (X i q).card ≤ 4 * hgt k ∧ (Y i q).card ≤ 2 ∧
        (q.y.Hit t → X i q = ∅ ∧ Y i q = ∅)

def SingleTheorem : Prop :=
  ∀ {A C : Finset Rect}, Local A C → A.card ≤ 1 → ∀ (axis : Bool) (t : ℝ),
    ∃ X Y : Cuts, Plan A C X Y ∧ ∀ q ∈ C,
      (X q).card + (Y q).card ≤ 6 ∧
      ((if axis then q.x else q.y).Hit t → X q = ∅ ∧ Y q = ∅)

/-- D and E are the proposed black and red sets in this child.
If the child receives fresh red marks, no old red mark is inherited. -/
def Next (k : ℕ) (B R : Finset ℝ) (q : Rect) (X Y : Finset ℝ) : Prop :=
  ∃ D E : Finset ℝ, Disjoint D E ∧ Safe (width k) (hgt k) D E ∧ E.card ≤ 2*k ∧
    inside B q.x.l q.x.r ⊆ D ∧ inside R q.x.l q.x.r ⊆ D ∪ E ∧
    ((E ⊆ R ∧ Y = ∅ ∧ X ⊆ D) ∨
     (D.card < width k ∧ inside R q.x.l q.x.r = ∅ ∧ X ⊆ D ∪ E ∧ Y.card ≤ 2))

def OrdinaryTheorem : Prop :=
  ∀ {k : ℕ} {A C : Finset Rect} {B R : Finset ℝ}, Local A C → A.card ≤ k →
    Disjoint B R → Safe (width k) (hgt k) B R → R.card ≤ 2*k →
    (∀ a ∈ A, Avoid a.x B) →
    ∃ (U : Finset Rect) (X Y : Cuts), U ⊆ A ∧ (A \ U).card ≤ B.card + 1 ∧
      Plan U C X Y ∧ ∀ q ∈ C, Next k B R q (X q) (Y q)

end Guillotine
