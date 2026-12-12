module

public import Guillotine.ForestBundle
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The preliminary tree invariant

A record is an original rectangle whose first cut has already occurred.
The wall condition uses the entire original rectangle, even where the
current piece contains only a fragment. Records at perpendicular walls
are disjoint. A vacancy is required only when recursion starts.

Each unassigned label counts twice and each record once. Thus assigning
one or more rectangles, or forgetting a single record, gives a strict
decrease down a branch.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace ForestProof
variable {k : ℕ} {d : Bool} {U V S T A B C D : Family} {a b q : Rect}
variable {w v z : Wall} {p t : ℝ}
variable {M N : Records}


structure Board (U : Family) (M : Records) : Prop where
  pack : Packing U
  clear : ∀ w, ∀ a ∈ M w, ∀ b ∈ U, a.Apart b
  cross : ∀ w v : Wall, v.1 ≠ w.1 → ∀ a ∈ M w, ∀ b ∈ M v, a.Apart b
  wall : ∀ w, ∀ a ∈ M w, ∀ b ∈ U, (edge w a).l ≤ (edge w b).l

theorem Board.sub (h : Board U M) (s : V ⊆ U) (t : ∀ z, N z ⊆ M z) : Board V N :=
  ⟨h.pack.sub s,fun w a ha b hb => h.clear w a (t _ ha) b (s hb),
   fun w v e a ha b hb => h.cross w v e a (t _ ha) b (t _ hb),
   fun w a ha b hb => h.wall w a (t _ ha) b (s hb)⟩

theorem Board.assign (h : Board U M) (s : V ⊆ U) (t : A ⊆ U)
    (first : ∀ a ∈ A, ∀ b ∈ V, (edge w a).l < (edge w b).l) :
    Board V (put M w A) := by
  refine ⟨h.pack.sub s,?_,?_,?_⟩
  · intro z a ha b hb
    by_cases e : z = w
    · subst z
      rw [put_same] at ha
      exact h.pack a (t ha) b (s hb) (by
        intro g
        subst b
        exact lt_irrefl _ (first _ ha _ hb))
    rw [put_other e] at ha
    exact h.clear z _ ha _ (s hb)
  · intro z v ne a ha b hb
    by_cases x : z = w
    · subst z
      have y : v ≠ w := fun d => ne (congrArg Prod.fst d)
      rw [put_same] at ha
      rw [put_other y] at hb
      exact (h.clear v _ hb _ (t ha)).swap
    rw [put_other x] at ha
    by_cases y : v = w
    · subst v
      rw [put_same] at hb
      exact h.clear z _ ha _ (t hb)
    rw [put_other y] at hb
    exact h.cross z v ne _ ha _ hb
  · intro z a ha b hb
    by_cases e : z = w
    · subst z
      rw [put_same] at ha
      exact (first _ ha _ hb).le
    rw [put_other e] at ha
    exact h.wall z _ ha _ (s hb)

def count (M : Records) := ∑ z, (M z).card

def fuel (U : Family) (M : Records) := 2 * U.card + count M

theorem count_put (M : Records) (w : Wall) (A : Family) :
    count (put M w A) + (M w).card = count M + A.card := by
  have h : (∑ z ∈ univ.erase w, (put M w A z).card) = ∑ z ∈ univ.erase w, (M z).card :=
    sum_congr rfl fun z hz => by rw [put_other (mem_erase.mp hz).1]
  unfold count
  rw [← sum_erase_add _ _ (mem_univ w),h,put_same]
  rw [← sum_erase_add univ (fun z => (M z).card) (mem_univ w)]
  omega

theorem fuel_assigned (M : Records) (s : V ⊆ U) (t : A ⊆ U)
    (first : ∀ a ∈ A, ∀ b ∈ V, (edge w a).l < (edge w b).l) :
    fuel V (put M w A) + A.card + (M w).card ≤ fuel U M := by
  have dis : Disjoint A V := disjoint_left.mpr fun a ha hb => lt_irrefl _ (first a ha a hb)
  have c := card_le_card (union_subset t s)
  rw [card_union_of_disjoint dis] at c
  have g := count_put M w A
  unfold fuel
  omega

theorem fuel_forget (s : V ⊆ U) (t : ∀ z, N z ⊆ M z)
    (ha : a ∈ M w) (drop : a ∉ N w) : fuel V N < fuel U M := by
  have m : count N < count M := by
    apply sum_lt_sum (fun z _ => card_le_card (t z))
    exact ⟨w,mem_univ _,card_lt_card ⟨t w,fun h => drop (h ha)⟩⟩
  unfold fuel
  have c := card_le_card s
  omega

def Vacant (M : Records) : Prop := ∃ z, M z = ∅

def Smaller (k n : ℕ) : Prop :=
  ∀ (V : Family) (N : Records), fuel V N < n → V.card ≤ k →
    Board V N → Vacant N → Bundle k V N

/-- Obtain a bundle after forgetting records which miss every possible
root of the smaller active family. -/
theorem forget (h : Board U M) (sm : U.card ≤ k) (sub : V ⊆ U)
    (ih : Smaller k (fuel U M)) (t : ∀ z, N z ⊆ M z)
    (ha : a ∈ M w) (drop : a ∉ N w) (vac : Vacant N)
    (safe : ∀ q, Tight V q → ∀ z, ∀ b ∈ M z, b ∉ N z → b.Apart q) :
    Bundle k V M := by
  have e := ih V N (fuel_forget sub t ha drop) ((card_le_card sub).trans sm)
    (h.sub sub t) vac
  apply e.restore
  intro z q tq av b hb
  by_cases l : b ∈ N z
  · exact av _ l
  exact safe _ tq _ _ hb l

end ForestProof
end Guillotine
