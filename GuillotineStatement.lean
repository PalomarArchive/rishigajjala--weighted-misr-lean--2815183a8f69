module

public import RectangleModel
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Guillotine coloring and the exact weighted guillotine program

This file contains only definitions and statements. See Check.lean for
the corresponding proofs and the specific algorithm used.

An interval has positive length. Contact of two closed rectangles at the boundary
is allowed. In a slicing tree a nontrivial vertical split of S ∪ T places all
of S to the left of a common coordinate and all of T to its right. The split
spans the current sheet. With both sets nonempty this coordinate is strictly
inside the sheet by positivity. A split with an empty side can be suppressed.
Horizontal splits have the transposed conditions.
-/

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

@[ext] structure Iv where
  l : ℝ
  r : ℝ
  pos : l < r
deriving DecidableEq

@[ext] structure Rect where
  x : Iv
  y : Iv
deriving DecidableEq

def Iv.Hit (I : Iv) (z : ℝ) : Prop := I.l < z ∧ z < I.r
def Iv.Inside (I J : Iv) : Prop := J.l ≤ I.l ∧ I.r ≤ J.r
def Iv.Away (I J : Iv) : Prop := I.r ≤ J.l ∨ J.r ≤ I.l
def Iv.Meets (I J : Iv) : Prop := I.l < J.r ∧ J.l < I.r

def Rect.Within (A Q : Rect) : Prop := A.x.Inside Q.x ∧ A.y.Inside Q.y
def Rect.Apart (A Q : Rect) : Prop := A.x.Away Q.x ∨ A.y.Away Q.y
def Packing (S : Finset Rect) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A.Apart B

def SplitAt (f : Rect → Iv) (t : ℝ) (S T : Finset Rect) : Prop :=
  (∀ A ∈ S, (f A).r ≤ t) ∧ (∀ A ∈ T, t ≤ (f A).l)

inductive Sep : Finset Rect → Prop
  | leaf {S} (small : S.card ≤ 1) : Sep S
  | vertical {S T} (t : ℝ) (cut : SplitAt Rect.x t S T)
      (left : Sep S) (right : Sep T) : Sep (S ∪ T)
  | horizontal {S T} (t : ℝ) (cut : SplitAt Rect.y t S T)
      (lower : Sep S) (upper : Sep T) : Sep (S ∪ T)

/-- A cover by k separable families. One may choose one of its covering
colors for each rectangle, since separability passes to subsets. -/
def Colorable (k : ℕ) (S : Finset Rect) : Prop :=
  ∃ parts : Fin k → Finset Rect,
    (∀ i, parts i ⊆ S ∧ Sep (parts i)) ∧ ∀ A ∈ S, ∃ i, A ∈ parts i

def tower : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 ^ tower t

/-- This form states the log-star bound by the height of a binary tower.
The constant is uniform in the height, the geometry and the packing. -/
def ColoringTheorem : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, ∀ S : Finset Rect, Packing S →
    S.card ≤ tower t → Colorable (C * (t+1)) S

def WeightTheorem : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, ∀ S : Finset Rect, Packing S → S.card ≤ tower t →
    ∀ w : Rect → ℝ, (∀ A ∈ S, 0 ≤ w A) →
    ∃ T ⊆ S, Sep T ∧ (∑ A ∈ S, w A) ≤ (↑(C * (t+1)) : ℝ) * ∑ A ∈ T, w A

/-- One fixed partition. Each rectangle has a single color, chosen
without being given the weights. The quantifier on S includes ties. -/
def PartitionTheorem : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, ∀ S : Finset Rect, Packing S → S.card ≤ tower t →
    ∃ color : Rect → Fin (C * (t+1)), ∀ i, Sep (S.filter (fun a => color a = i))

/-- A characterization of the base-two iterated logarithm on integers. -/
def Height (n t : ℕ) : Prop :=
  n ≤ tower t ∧ ∀ j : ℕ, j < t → tower j < n

/-- One packing of each size simultaneously witnesses both lower
bounds. Its rectangles all have weight one. -/
def TightExample (solve : Finset Rect → (Rect → ℝ) → Finset Rect) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (t : ℕ) (S : Finset Rect),
    Height n t ∧ Packing S ∧ S.card = n ∧
    (∀ T ⊆ S, Sep T → (t+1)*T.card ≤ 16*n) ∧
    (t+1)*(solve S (fun _ => 1)).card ≤ 16*n ∧
    ∀ k : ℕ, Colorable k S → t+1 ≤ 16*k

/- Exact weighted optimization on arbitrary input families. -/

def GuillDP (solve : Finset Rect → (Rect → ℝ) → Finset Rect) : Prop :=
  ∀ S w, (∀ a ∈ S, 0 ≤ w a) →
    solve S w ⊆ S ∧ Sep (solve S w) ∧
    ∀ T ⊆ S, Sep T → (∑ a ∈ T, w a) ≤ ∑ a ∈ solve S w, w a

def GuillRatio (solve : Finset Rect → (Rect → ℝ) → Finset Rect) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, ∀ S w, (∀ a ∈ S, 0 ≤ w a) →
    solve S w ⊆ S ∧ Sep (solve S w) ∧
    ∀ P ⊆ S, Packing P → P.card ≤ tower t →
      (∑ a ∈ P, w a) ≤ (↑(C * (t+1)) : ℝ) * ∑ a ∈ solve S w, w a

def Sharpness : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ S : Finset Rect, Packing S ∧ S.card = n ∧
      ∀ T ⊆ S, Sep T → ∀ t : ℕ, tower t < n → (t+1)*T.card ≤ C*n

/-- Distinct closed rectangles have a positive gap on at least one axis. -/
def ClosedPacking (S : Finset Rect) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
    A.x.r < B.x.l ∨ B.x.r < A.x.l ∨ A.y.r < B.y.l ∨ B.y.r < A.y.l

/-- Even sides on different axes have distinct coordinates. -/
def IntegerGrid (S : Finset Rect) : Prop :=
  (S.biUnion fun A => {A.x.l, A.x.r, A.y.l, A.y.r}) =
    (range (4*S.card)).image (fun i : ℕ => (i : ℝ))

/-- A single closed-disjoint packing of each size attains all three lower bounds. -/
def StrictExample (solve : Finset Rect → (Rect → ℝ) → Finset Rect) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (t : ℕ) (S : Finset Rect),
    Height n t ∧ Packing S ∧ ClosedPacking S ∧ IntegerGrid S ∧ S.card = n ∧
    (∀ T ⊆ S, Sep T → (t+1)*T.card ≤ 16*n) ∧
    (t+1)*(solve S (fun _ => 1)).card ≤ 16*n ∧
    ∀ k : ℕ, Colorable k S → t+1 ≤ 16*k

/-- Apply the ceiling of log base two until at most one remains.
The counter n is a bound on the number of steps for an input n. -/
def logSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n => if n ≤ 1 then 0 else logSteps fuel (Nat.clog 2 n) + 1

def logStar (n : ℕ) := logSteps n n

def value (w : Rect → ℝ) (S : Finset Rect) := ∑ a ∈ S, w a

/-- Optimize over all packings in a possibly intersecting input.
The empty answer is always available. -/
def opt (S : Finset Rect) (w : Rect → ℝ) : ℝ :=
  (insert ∅ (S.powerset.filter Packing)).sup' (insert_nonempty _ _) (value w)

def guillOpt (S : Finset Rect) (w : Rect → ℝ) : ℝ :=
  (insert ∅ (S.powerset.filter Sep)).sup' (insert_nonempty _ _) (value w)

/-- Both bounds in Theorem 2. The first clause identifies the actual
table output. The upper bound includes every possible comparison size.
The lower bound uses closed-disjoint unit-weight inputs for every n. -/
def LogStarBound (solve : Finset Rect → (Rect → ℝ) → Finset Rect) : Prop :=
  (∀ S w, solve S w ⊆ S ∧ Sep (solve S w) ∧
    value w (solve S w) = guillOpt S w) ∧
  (∃ C : ℕ, 0 < C ∧
    (∀ S : Finset Rect, Packing S →
      ∃ color : Rect → Fin (C * (1 + logStar S.card)),
        ∀ i, Sep (S.filter (fun a => color a = i))) ∧
    (∀ S w, (∀ a ∈ S, 0 ≤ w a) → ∀ P ⊆ S, Packing P →
      value w P ≤ (↑(C * (1 + logStar P.card)) : ℝ) * guillOpt S w) ∧
    (∀ S w, (∀ a ∈ S, 0 ≤ w a) → 0 < opt S w →
      0 < guillOpt S w ∧ opt S w / guillOpt S w ≤ ↑(C * (1 + logStar S.card)))) ∧
  (∀ n : ℕ, 0 < n → ∃ S : Finset Rect,
    S.card = n ∧ ClosedPacking S ∧ IntegerGrid S ∧
    opt S (fun _ => 1) = n ∧ 0 < guillOpt S (fun _ => 1) ∧
    ((1 + logStar n : ℕ) : ℝ) / 16 ≤ opt S (fun _ => 1) / guillOpt S (fun _ => 1) ∧
    ∀ k : ℕ, Colorable k S → 1 + logStar n ≤ 16*k)

/- Strict cuts for the labelled inputs of Challenge.lean. -/
open MWISR

def closedAxis (R : Rectangles) (d : Bool) (i : ℕ) : Seg :=
  if d then (R i).X else (R i).Y

def ClosedCut (R : Rectangles) (d : Bool) (p : ℝ) (U V : Family) : Prop :=
  (∀ i ∈ U, (closedAxis R d i).hi < p) ∧ (∀ j ∈ V, p < (closedAxis R d j).lo)

inductive ClosedSep (R : Rectangles) : Family → Prop
  | leaf {U} (small : U.card ≤ 1) : ClosedSep R U
  | split {U V} (d : Bool) (p : ℝ) (cut : ClosedCut R d p U V)
      (low : ClosedSep R U) (high : ClosedSep R V) : ClosedSep R (U ∪ V)

abbrev LabelSolver := Family → Rectangles → Values → Family

/-- Exact optimization among slicing trees whose cuts avoid the closed
rectangles entirely. This does not permit cuts along their boundaries. -/
def ClosedDP (solve : LabelSolver) : Prop :=
  ∀ s R w, solve s R w ∈ packings s R ∧ ClosedSep R (solve s R w) ∧
    ∀ T ⊆ s, ClosedSep R T → (∑ i ∈ T, w i) ≤ ∑ i ∈ solve s R w, w i

/-- The comparison may be any closed-disjoint packing contained in the
input. The number t controls its cardinality and the same solver output
competes with all choices of t. -/
def ClosedRatio (solve : LabelSolver) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ s R w, (∀ i ∈ s, 0 ≤ w i) →
    solve s R w ∈ packings s R ∧ ClosedSep R (solve s R w) ∧
    ∀ P ∈ packings s R, ∀ t : ℕ, P.card ≤ tower t →
      (∑ i ∈ P, w i) ≤ (↑(C * (t+1)) : ℝ) * ∑ i ∈ solve s R w, w i

end Guillotine
