module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Mathematical statements used for the independent audit

No project modules are imported. An input supplies rectangles and weights
only on its finite set of labels. Conflict tests use the four endpoints.
The LP is defined by graph cliques. All benchmarks are integral maxima
or attained fractional maxima. Computation costs are separate.
-/
noncomputable section
namespace Article
open Finset
open scoped Classical
set_option autoImplicit false

abbrev Labels := Finset ℕ

structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  orderX : left ≤ right
  orderY : bottom ≤ top

structure Family where
  ids : Labels
  data : ∀ i, i ∈ ids → Rectangle

abbrev Weights (F : Family) := ∀ i, i ∈ F.ids → ℝ

def Family.box (F : Family) (i : ℕ) : Rectangle :=
  if h : i ∈ F.ids then F.data i h else ⟨0,0,0,0,le_rfl,le_rfl⟩

def extend {F : Family} (w : Weights F) (i : ℕ) : ℝ :=
  if h : i ∈ F.ids then w i h else 0

def ones (F : Family) : Weights F := fun _ _ => 1

def weight {F : Family} (w : Weights F) (A : Labels) : ℝ :=
  ∑ i ∈ A, extend w i

def Nonnegative {F : Family} (w : Weights F) : Prop :=
  ∀ i (h : i ∈ F.ids), 0 ≤ w i h

inductive Convention | closed | interior
inductive Rule | gap | boundary
open Convention Rule

/-- Closed inputs include points and segments. -/
def Valid (c : Convention) (F : Family) : Prop :=
  c = interior → ∀ i ∈ F.ids, (F.box i).left < (F.box i).right ∧
    (F.box i).bottom < (F.box i).top

def policy : Convention → Rule
  | closed => gap
  | interior => boundary

def before : Rule → ℝ → ℝ → Prop
  | gap => fun r l => r < l
  | boundary => fun r l => r ≤ l

def Apart (c : Convention) (a b : Rectangle) : Prop :=
  (before (policy c) a.right b.left ∨ before (policy c) b.right a.left) ∨
  (before (policy c) a.top b.bottom ∨ before (policy c) b.top a.bottom)

def Packing (c : Convention) (F : Family) (A : Labels) : Prop :=
  A ⊆ F.ids ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Apart c (F.box i) (F.box j)

def feasibleSets (c : Convention) (F : Family) :=
  F.ids.powerset.filter (Packing c F)

def maximum {F : Family} (w : Weights F) (choices : Finset Labels) : ℝ :=
  (insert ∅ choices).sup' (insert_nonempty _ _) (weight w)

def OPT (c : Convention) (F : Family) (w : Weights F) : ℝ :=
  maximum w (feasibleSets c F)

abbrev Solver := Convention → (F : Family) → Weights F → Labels

/-- Theorem 1, output quality. -/
def Theorem1 (algorithm : ℝ → Solver) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
    Packing c F (algorithm ε c F w) ∧ OPT c F w / (2 + ε) ≤ weight w (algorithm ε c F w)

def Clique (c : Convention) (F : Family) (A : Labels) : Prop :=
  A ⊆ F.ids ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ Apart c (F.box i) (F.box j)

/-- Capacity is tested on all cliques, including singletons. -/
def Feasible (c : Convention) (F : Family) (x : Weights F) : Prop :=
  Nonnegative x ∧ ∀ A, Clique c F A → weight x A ≤ 1

def objective {F : Family} (w x : Weights F) : ℝ :=
  ∑ i ∈ F.ids, extend w i * extend x i

/-- Theorem 3, integrality gap and output quality for an attained LP optimum. -/
def Theorem3 (round : Solver) : Prop :=
  ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
    Packing c F (round c F w) ∧
    ∃ x : Weights F, Feasible c F x ∧
      (∀ y : Weights F, Feasible c F y → objective w y ≤ objective w x) ∧
      objective w x ≤ (2:ℝ)^18 * OPT c F w ∧
      objective w x / (2:ℝ)^18 ≤ weight w (round c F w)

/-- Corollary 33. It suffices to take ω equal to the maximum clique size. -/
def FractionalColoring : Prop :=
  ∀ c F, Valid c F → ∀ ω : ℕ, (∀ A, Clique c F A → A.card ≤ ω) →
  ∃ z : Labels → ℝ, (∀ A ∈ feasibleSets c F, 0 ≤ z A) ∧
    (∑ A ∈ feasibleSets c F, z A) ≤ (2:ℝ)^18 * ω ∧
    ∀ i ∈ F.ids, 1 ≤ ∑ A ∈ feasibleSets c F with i ∈ A, z A

/-- True denotes a vertical split. A single coordinate separates the groups
iff every end in the first precedes every start in the second. -/
def endAt (d : Bool) (a : Rectangle) := if d then a.right else a.top
def startAt (d : Bool) (a : Rectangle) := if d then a.left else a.bottom

/-- Every nontrivial cut partitions the labels into two nonempty disjoint
groups. Each rectangle belongs intact to one child. -/
inductive Slices (r : Rule) (F : Family) : Labels → Prop
  | leaf {U} (h : U.card ≤ 1) : Slices r F U
  | cut {U V : Labels} (d : Bool) (u : U.Nonempty) (v : V.Nonempty)
      (dis : Disjoint U V)
      (sep : ∀ i ∈ U, ∀ j ∈ V,
        before r (endAt d (F.box i)) (startAt d (F.box j)))
      (a : Slices r F U) (b : Slices r F V) : Slices r F (U ∪ V)

def OPTg (c : Convention) (r : Rule) (F : Family) (w : Weights F) : ℝ :=
  maximum w ((feasibleSets c F).filter (Slices r F))

def tower : ℕ → ℕ
  | 0 => 1
  | t+1 => 2 ^ tower t

def Star (L : ℕ → ℕ) : Prop := ∀ n t, L n ≤ t ↔ n ≤ tower t

def Partition (F : Family) (k : ℕ) : Prop :=
  ∃ paint : ℕ → Fin k, ∀ i, Slices boundary F (F.ids.filter (fun j => paint j = i))

/-- Theorem 2. This tests the original boundary-allowing objective even for
closed conflicts, with packing and slicing as separate constraints. -/
def Theorem2 (L : ℕ → ℕ) : Prop :=
  Star L ∧
  (∃ C : ℕ, 0 < C ∧
    (∀ F, Valid interior F → Packing interior F F.ids → Partition F (C * (1 + L F.ids.card))) ∧
    (∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      (∀ P, Packing c F P →
        weight w P ≤ ↑(C * (1 + L P.card)) * OPTg c boundary F w) ∧
      (0 < OPT c F w → 0 < OPTg c boundary F w ∧
        OPT c F w / OPTg c boundary F w ≤ ↑(C * (1 + L F.ids.card))))) ∧
  (∀ n : ℕ, 0 < n → ∃ F, F.ids.card = n ∧ Valid interior F ∧ Packing closed F F.ids ∧
    (∀ c, OPT c F (ones F) = ↑n ∧ 0 < OPTg c boundary F (ones F) ∧
      ((1 + L n : ℕ) : ℝ) / 16 ≤ OPT c F (ones F) / OPTg c boundary F (ones F)) ∧
    ∀ k, Partition F k → 1 + L n ≤ 16 * k)

/-- The supplementary DP statement distinguishes the two cut policies. -/
def ExactDP (dp : Solver) : Prop :=
  ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
    Packing c F (dp c F w) ∧ Slices (policy c) F (dp c F w) ∧
    weight w (dp c F w) = OPTg c (policy c) F w

end Article
