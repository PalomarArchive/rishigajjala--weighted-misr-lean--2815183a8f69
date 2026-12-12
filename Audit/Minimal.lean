module

public import Audit.Tie

@[expose] public section

/-! Four labels are necessary. For a three-element closed packing one
axis separates two of the three pairs. These pairs share a vertex.
The order on that axis then isolates at least one rectangle. -/
noncomputable section
namespace Article.Minimal
open Finset Convention Rule
open Guillotine (ClosedSep closedAxis)
open scoped Classical
set_option autoImplicit false

variable {F : Family} {a b c : ℕ} {d : Bool} {U : Labels}

def L (F : Family) (d : Bool) (a b : ℕ) : Prop :=
  (closedAxis (raw F) d a).hi < (closedAxis (raw F) d b).lo

def Axis (F : Family) (d : Bool) (a b : ℕ) : Prop :=
  L F d a b ∨ L F d b a

private lemma rev (h : Axis F d a b) : Axis F d b a := Or.symm h

private lemma chain (h : L F d a b) (k : L F d b c) : L F d a c :=
  lt_trans h (lt_of_le_of_lt (closedAxis (raw F) d b).good k)

private lemma one (F : Family) (a : ℕ) : ClosedSep (raw F) {a} := .leaf (by simp)

private lemma ordered (h : L F d a b) : ClosedSep (raw F) {a,b} := by
  have t := ClosedSep.join d (one F a) (one F b) (by
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact h)
  simpa using t

private lemma pair (h : Axis F d a b) : ClosedSep (raw F) {a,b} := by
  rcases h with x|x
  · exact ordered x
  · rw [pair_comm]; exact ordered x

private lemma low (h : L F d a b) (k : L F d a c) (t : ClosedSep (raw F) {b,c}) :
    ClosedSep (raw F) {a,b,c} := by
  have r := ClosedSep.join d (one F a) t (by
    intro i hi j hj
    rw [mem_singleton.mp hi]
    rcases mem_insert.mp hj with rfl|z
    · exact h
    · rw [mem_singleton.mp z]
      exact k)
  rw [singleton_union] at r
  exact r

private lemma high (h : L F d b a) (k : L F d c a) (t : ClosedSep (raw F) {b,c}) :
    ClosedSep (raw F) {a,b,c} := by
  have r := ClosedSep.join d t (one F a) (by
    intro i hi j hj
    rw [mem_singleton.mp hj]
    rcases mem_insert.mp hi with rfl|z
    · exact h
    · rw [mem_singleton.mp z]
      exact k)
  rw [union_comm] at r
  rw [singleton_union] at r
  exact r

private lemma fork (h : Axis F d a b) (k : Axis F d a c) (t : ClosedSep (raw F) {b,c}) :
    ClosedSep (raw F) {a,b,c} := by
  rcases h with ab|ba <;> rcases k with ac|ca
  · exact low ab ac t
  · rw [show ({a,b,c} : Labels) = {c,a,b} by ext; simp; tauto]
    exact low ca (chain ca ab) (ordered ab)
  · rw [insert_comm]
    exact low ba (chain ba ac) (ordered ac)
  · exact high ba ca t

private lemma triple (i : Axis F true a b ∨ Axis F false a b)
    (j : Axis F true a c ∨ Axis F false a c)
    (k : Axis F true b c ∨ Axis F false b c) :
    ClosedSep (raw F) {a,b,c} := by
  have ab := i.elim pair pair
  have ac := j.elim pair pair
  have bc := k.elim pair pair
  have atB {u : Bool} (m : Axis F u a b) (n : Axis F u b c) :
      ClosedSep (raw F) {a,b,c} := by
    rw [insert_comm]; exact fork (rev m) n ac
  have atC {u : Bool} (m : Axis F u a c) (n : Axis F u b c) :
      ClosedSep (raw F) {a,b,c} := by
    rw [show ({a,b,c} : Labels) = {c,a,b} by ext; simp; tauto]
    exact fork (rev m) (rev n) ab
  rcases i with i|i <;> rcases j with j|j
  · exact fork i j bc
  · exact k.elim (atB i) (atC j)
  · exact k.elim (atC j) (atB i)
  · exact fork i j bc

theorem slice (h : Packing closed F U) (size : U.card ≤ 3) : Slices gap F U := by
  have ok (x : ℕ) (u : x ∈ U) (y : ℕ) (v : y ∈ U) (ne : x ≠ y) :
      Axis F true x y ∨ Axis F false x y := h.2 x u y v ne
  refine of_strict (c := closed) (fun e => by cases e) h.1 ?_
  rcases (show U.card ≤ 1 ∨ U.card = 2 ∨ U.card = 3 by omega) with l|m|n
  · exact .leaf l
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp m
    exact (ok x (by simp) y (by simp) ne).elim pair pair
  · obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp n
    exact triple (ok _ (by simp) _ (by simp) xy) (ok _ (by simp) _ (by simp) xz)
      (ok _ (by simp) _ (by simp) yz)

/-- The strict, boundary-allowing and unrestricted optima coincide on
all inputs of at most three closed rectangles, for every weighting. -/
theorem small (F : Family) (w : Weights F) (h : F.ids.card ≤ 3) :
    OPTg closed gap F w = OPT closed F w ∧ OPTg closed boundary F w = OPT closed F w := by
  obtain ⟨U,p,e⟩ := attain_opt closed F w
  have low := e.trans_le (le_optg p (slice p ((card_le_card p.1).trans h)) w)
  obtain ⟨a,b⟩ := optimum_order closed F w
  exact ⟨le_antisymm (a.trans b) low,le_antisymm b (low.trans a)⟩

end Article.Minimal
