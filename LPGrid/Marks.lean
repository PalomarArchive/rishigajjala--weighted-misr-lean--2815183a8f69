module

public import LPGrid.Labels

@[expose] public section

/-!
# Finite scale and mark table

Test each scale at each pair of starts. A rectangle with no passing pair
uses scale one and its lower left corner. The original removal predicate
over all points appears only in the proof that these finite tests suffice.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPGrid
open Geo

abbrev Test := ℕ × Point
abbrev MarkTable := List (ℕ × Test)

variable {s : Family} {R : Rectangles} {m : Mass} {L i W : ℕ}
  {A : Labels s R m L}

def tests (A : Labels s R m L) (i : ℕ) : Finset Test :=
  (scales L ×ˢ grid s R).filter fun u => A.Pass i u.1 u.2

def fallback (R : Rectangles) (i : ℕ) : Test := (1,(R i).X.lo,(R i).Y.lo)

def best (A : Labels s R m L) (i : ℕ) : Test :=
  top Prod.fst (fallback R i) (tests A i)

theorem scale_card (L : ℕ) : (scales L).card ≤ L+1 :=
  card_image_le.trans (card_range _).le

theorem trial_count (s : Family) (R : Rectangles) (L : ℕ) :
    (scales L ×ˢ grid s R).card ≤ (L+1) * s.card^2 := by
  rw [card_product]
  exact Nat.mul_le_mul (scale_card L) (grid_card s R)

theorem tests_card (A : Labels s R m L) (i : ℕ) :
    (tests A i).card ≤ (L+1) * s.card^2 :=
  (card_filter_le _ _).trans (trial_count s R L)

theorem max_scale (hi : i ∈ s) (one : 1 ≤ W)
    (max : ∀ z ∈ tests A i, z.1 ≤ W) : A.rem i ≤ W := by
  have e : A.rem i ∈ A.choices i := max'_mem _ (A.choices_ne i)
  rcases (mem_filter.mp e).2 with eq | ⟨p,hp⟩
  · exact eq.le.trans one
  obtain ⟨q,hq,h⟩ := shift_pass hi hp
  exact max (A.rem i,q) (mem_filter.mpr ⟨mem_product.mpr ⟨A.rem_mem i,hq⟩,h⟩)

def Correct (A : Labels s R m L) (i : ℕ) (z : Test) : Prop :=
  z.1 = A.rem i ∧ z.2 ∈ grid s R ∧ (R i).Hit z.2 ∧ (1 < z.1 → A.Pass i z.1 z.2)

theorem best_spec (A : Labels s R m L) (hi : i ∈ s) : Correct A i (best A i) := by
  by_cases h : (tests A i).Nonempty
  · obtain ⟨mem,max⟩ := top_spec Prod.fst (fallback R i) h
    obtain ⟨hm,hp⟩ := mem_filter.mp mem
    obtain ⟨scale,inGrid⟩ := mem_product.mp hm
    exact ⟨le_antisymm (A.rem_ge scale hp) (max_scale hi (scale_pos scale) max),
      inGrid,hp.1,fun _ => hp⟩
  rw [best,top,dite_eq_right h]
  exact ⟨le_antisymm (scale_pos (A.rem_mem i))
      (max_scale hi le_rfl (fun z hz => (h ⟨z,hz⟩).elim)),
    mem_product.mpr ⟨mem_image_of_mem (fun j => (R j).X.lo) hi,
      mem_image_of_mem (fun j => (R j).Y.lo) hi⟩,
    ⟨hit_lo _,hit_lo _⟩,fun lt => (lt_irrefl 1 lt).elim⟩

def tabulate (A : Labels s R m L) : MarkTable :=
  s.toList.map fun i => (i,best A i)

theorem tabulate_length (A : Labels s R m L) : (tabulate A).length = s.card := by
  rw [tabulate,List.length_map,length_toList]

def readMark (R : Rectangles) (T : MarkTable) (i : ℕ) : Test :=
  (T.lookup i).getD (fallback R i)

private theorem find_value (f : ℕ → Test) {l : List ℕ} (hi : i ∈ l) :
    List.lookup i (l.map fun j => (j,f j)) = some (f i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : i = j
    · subst j
      simp
    simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr h] using
      ih ((List.mem_cons.mp hi).resolve_left h)

theorem table_spec (A : Labels s R m L) (hi : i ∈ s) :
    Correct A i (readMark R (tabulate A) i) := by
  rw [readMark,tabulate,find_value (best A) (mem_toList.mpr hi)]
  exact best_spec A hi

end MWISR.LPGrid
