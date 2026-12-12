module

public import GuillotineStatement
public import Guillotine.DPGrid
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Separating coincident side coordinates

Each occurrence of a side receives its own rank. At the same old coordinate
an upper endpoint precedes every lower endpoint. This changes weak separation
to strict separation and leaves all strict overlaps intact.
-/
noncomputable section
namespace Guillotine.StrictRank
open Finset GridDP
open scoped Classical
set_option autoImplicit false

variable {S : Finset Rect}

/-- A rectangle, an axis, and a flag indicating a lower endpoint. -/
abbrev Mark (S : Finset Rect) := ↥S × Bool × Bool

def side (A : Rect) (d lo : Bool) : ℝ :=
  if lo then (proj d A).l else (proj d A).r

/-- The last field breaks remaining ties arbitrarily. -/
def key (m : Mark S) : ℝ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (side m.1.val m.2.1 m.2.2, toLex (m.2.2, (Fintype.equivFin _ m).val))

theorem key_inj : Function.Injective (key (S := S)) := by
  intro a b e
  apply (Fintype.equivFin (Mark S)).injective
  apply Fin.ext
  exact congrArg (fun u : ℝ ×ₗ (Bool ×ₗ ℕ) => (ofLex (ofLex u).2).2) e

def before (m : Mark S) := univ.filter (fun p : Mark S => key p < key m)

def rank (m : Mark S) : ℕ := (before m).card

theorem rank_lt {a b : Mark S} (h : key a < key b) : rank a < rank b := by
  apply card_lt_card
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2).trans h⟩
  · intro sub
    have ha : a ∈ before b := mem_filter.mpr ⟨mem_univ _, h⟩
    exact lt_irrefl _ (mem_filter.mp (sub ha)).2

theorem rank_inj : Function.Injective (rank (S := S)) := by
  intro a b e
  rcases lt_trichotomy (key a) (key b) with lt|eq|gt
  · exact ((rank_lt lt).ne e).elim
  · exact key_inj eq
  · exact ((rank_lt gt).ne e.symm).elim

theorem ranks (S : Finset Rect) :
    univ.image (rank (S := S)) = range (4*S.card) := by
  have size : (univ : Finset (Mark S)).card = 4*S.card := by
    simp [Mark, Fintype.card_prod, Nat.mul_comm]
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rw [mem_range, ← size]
    apply card_lt_card
    exact ⟨subset_univ _, fun sub => lt_irrefl _ (mem_filter.mp (sub (mem_univ a))).2⟩
  · rw [card_range, card_image_of_injective _ rank_inj, size]

def posAt (a : ↥S) (d lo : Bool) : ℝ := (rank (S := S) (a,d,lo) : ℝ)

theorem posAt_lt {a b : ↥S} {d e lo hi : Bool}
    (h : side a.val d lo < side b.val e hi) : posAt a d lo < posAt b e hi := by
  apply Nat.cast_lt.mpr
  apply rank_lt
  exact Prod.Lex.lt_iff.mpr (.inl h)

def interval (a : ↥S) (d : Bool) : Iv :=
  ⟨posAt a d true, posAt a d false, posAt_lt (proj d a.val).pos⟩

def placed (a : ↥S) : Rect := ⟨interval a true, interval a false⟩

theorem project (a : ↥S) (d : Bool) : proj d (placed a) = interval a d := by
  cases d <;> rfl

theorem place_inj : Function.Injective (placed (S := S)) := by
  intro a b h
  have e : posAt a true true = posAt b true true := congrArg (fun A => A.x.l) h
  have eq : rank (S := S) (a,true,true) = rank (S := S) (b,true,true) :=
    Nat.cast_injective (R := ℝ) e
  exact congrArg Prod.fst (rank_inj eq)

theorem forward {a b : ↥S} {d : Bool} (h : (proj d a.val).r ≤ (proj d b.val).l) :
    (proj d (placed a)).r < (proj d (placed b)).l := by
  rw [project,project]
  change posAt a d false < posAt b d true
  apply Nat.cast_lt.mpr
  apply rank_lt
  rcases h.eq_or_lt with eq|lt
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨eq,Prod.Lex.lt_iff.mpr (.inl Bool.false_lt_true)⟩)
  · exact Prod.Lex.lt_iff.mpr (.inl lt)

theorem backward {a b : ↥S} {d : Bool}
    (h : (proj d (placed a)).r ≤ (proj d (placed b)).l) :
    (proj d a.val).r ≤ (proj d b.val).l := by
  rw [project,project] at h
  exact le_of_not_gt fun lt => h.not_gt (posAt_lt (lo := true) (hi := false) lt)

end Guillotine.StrictRank
