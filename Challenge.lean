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
# Maximum weight independent set of rectangles

These statements use only Mathlib. They cover both conventions for intersections.
The three missing function bodies are filled by the modified table program, the
ordinary guillotine program and LP rounding in the proof development. The five
theorems constrain their outputs and give bounds on the geometric and LP optima.
Running time and deterministic tie breaking are outside these statements.
-/
noncomputable section
namespace Article
open Finset
open scoped Classical
set_option autoImplicit false

/-- A finite set of rectangle labels. -/
abbrev Labels := Finset ℕ

/-- Real endpoints in nondecreasing order on each axis. -/
structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  orderX : left ≤ right
  orderY : bottom ≤ top

/-- Labels distinguish rectangles even when their endpoints agree. -/
structure Family where
  ids : Labels
  data : ∀ i, i ∈ ids → Rectangle

/-- One real number per label, also used for LP variables. -/
abbrev Weights (F : Family) := ∀ i, i ∈ F.ids → ℝ

/-- The given rectangle at a label, extended by the origin off the input. -/
def Family.box (F : Family) (i : ℕ) : Rectangle :=
  if h : i ∈ F.ids then F.data i h else ⟨0,0,0,0,le_rfl,le_rfl⟩

/-- A vector on the input, extended by zero to all natural numbers. -/
def extend {F : Family} (w : Weights F) (i : ℕ) : ℝ :=
  if h : i ∈ F.ids then w i h else 0

/-- The unit weights. -/
def ones (F : Family) : Weights F := fun _ _ => 1

/-- Total weight of a set of labels. -/
def weight {F : Family} (w : Weights F) (A : Labels) : ℝ :=
  ∑ i ∈ A, extend w i

/-- Every input entry is nonnegative. -/
def Nonnegative {F : Family} (w : Weights F) : Prop :=
  ∀ i (h : i ∈ F.ids), 0 ≤ w i h

/-- Conflicts are intersections of closed sets or of their interiors. -/
inductive Convention | closed | interior

/-- A split requires a strict gap or permits equality at the cutting line. -/
inductive Rule | gap | boundary
open Convention Rule

/-- Interior conflicts require positive area. Closed inputs allow points and segments. -/
def Valid (c : Convention) (F : Family) : Prop :=
  c = interior → ∀ i ∈ F.ids, (F.box i).left < (F.box i).right ∧
    (F.box i).bottom < (F.box i).top

/-- The separation rule for conflicts and for the ordinary ranked program. -/
def policy : Convention → Rule
  | closed => gap
  | interior => boundary

/-- The first interval lies to the left of or below the second under the given rule. -/
def before : Rule → ℝ → ℝ → Prop
  | gap => fun r l => r < l
  | boundary => fun r l => r ≤ l

/-- The rectangles are separated on at least one axis. -/
def Apart (c : Convention) (a b : Rectangle) : Prop :=
  (before (policy c) a.right b.left ∨ before (policy c) b.right a.left) ∨
  (before (policy c) a.top b.bottom ∨ before (policy c) b.top a.bottom)

/-- A subset of input labels with no conflicting pair. -/
def Packing (c : Convention) (F : Family) (A : Labels) : Prop :=
  A ⊆ F.ids ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Apart c (F.box i) (F.box j)

/-- All packings, including the empty one. -/
def feasibleSets (c : Convention) (F : Family) :=
  F.ids.powerset.filter (Packing c F)

/-- Heaviest weight among the given subsets and the empty set. -/
def maximum {F : Family} (w : Weights F) (choices : Finset Labels) : ℝ :=
  (insert ∅ choices).sup' (insert_nonempty _ _) (weight w)

/-- The maximum weight of a packing. -/
def OPT (c : Convention) (F : Family) (w : Weights F) : ℝ :=
  maximum w (feasibleSets c F)

/-- A solver receives the convention and the weighted input alone. -/
abbrev Solver := Convention → (F : Family) → Weights F → Labels

/-! ## The modified program -/

/-- The modified table program, with accuracy fixed before the instance. -/
def table (ε : ℝ) : Solver := by sorry

/-- Theorem 1, output quality and the weight cutoff of Section 4. One positive
cutoff parameter works for all instances at the given accuracy. The last
condition forces the program to omit the lighter of two disjoint rectangles
of weights 1 and δ whenever 0 < δ < α/2. An exact solver would take both. -/
theorem modified_table (ε : ℝ) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1/20 ∧ 10*(2+ε)*α < ε ∧
    ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      Packing c F (table ε c F w) ∧
      OPT c F w / (2+ε) ≤ weight w (table ε c F w) ∧
      ∀ i ∈ table ε c F w, 0 < extend w i ∧
        ∀ j ∈ F.ids, α * extend w j ≤ (F.ids.card : ℝ) * extend w i := by
  sorry

/-! ## Guillotine cuts -/

/-- Right endpoint for a vertical split (`true`), top for a horizontal one (`false`). -/
def endAt (d : Bool) (a : Rectangle) := if d then a.right else a.top

/-- Left or bottom endpoint on the chosen axis. -/
def startAt (d : Bool) (a : Rectangle) := if d then a.left else a.bottom

/-- Every nontrivial cut partitions the labels into two nonempty disjoint
groups. In a fixed direction all ends in the first group must precede all starts
in the second, so one line separates the groups. Each rectangle stays intact. -/
inductive Slices (r : Rule) (F : Family) : Labels → Prop
  | leaf {U} (h : U.card ≤ 1) : Slices r F U
  | cut {U V : Labels} (d : Bool) (u : U.Nonempty) (v : V.Nonempty)
      (dis : Disjoint U V)
      (sep : ∀ i ∈ U, ∀ j ∈ V,
        before r (endAt d (F.box i)) (startAt d (F.box j)))
      (a : Slices r F U) (b : Slices r F V) : Slices r F (U ∪ V)

/-- Maximum weight subject to both conflict and cutting constraints. -/
def OPTg (c : Convention) (r : Rule) (F : Family) (w : Weights F) : ℝ :=
  maximum w ((feasibleSets c F).filter (Slices r F))

/-- The base-two tower of height `t`, starting from one at height zero. -/
def tower : ℕ → ℕ
  | 0 => 1
  | t+1 => 2 ^ tower t

/-- The inverse tower thresholds uniquely specify the iterated logarithm. -/
def Star (L : ℕ → ℕ) : Prop := ∀ n t, L n ≤ t ↔ n ≤ tower t

/-- A coloring with at most `k` colors in which each class admits cuts along sides. -/
def Partition (F : Family) (k : ℕ) : Prop :=
  ∃ paint : ℕ → Fin k, ∀ i, Slices boundary F (F.ids.filter (fun j => paint j = i))

/-- Theorem 2. The coloring is independent of weights. The upper bound applies
to every comparison packing. For each positive size one unit-weight example
witnesses the lower bounds on the ratio and on the number of classes. Cuts
may follow sides even when shared points count as conflicts. -/
theorem guillotine_bounds :
    ∃ L : ℕ → ℕ, Star L ∧
      (∃ C : ℕ, 0 < C ∧
        (∀ F, Valid interior F → Packing interior F F.ids →
          Partition F (C * (1 + L F.ids.card))) ∧
        (∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
          (∀ P, Packing c F P →
            weight w P ≤ ↑(C * (1 + L P.card)) * OPTg c boundary F w) ∧
          (0 < OPT c F w → 0 < OPTg c boundary F w ∧
            OPT c F w / OPTg c boundary F w ≤ ↑(C * (1 + L F.ids.card))))) ∧
      (∀ n : ℕ, 0 < n →
        ∃ F, F.ids.card = n ∧ Valid interior F ∧ Packing closed F F.ids ∧
          (∀ c, OPT c F (ones F) = ↑n ∧ 0 < OPTg c boundary F (ones F) ∧
            ((1 + L n : ℕ) : ℝ) / 16 ≤ OPT c F (ones F) / OPTg c boundary F (ones F)) ∧
          ∀ k, Partition F k → 1 + L n ≤ 16 * k) := by
  sorry

/-- The ordinary guillotine dynamic program under the two intersection conventions. -/
def dp : Solver := by sorry

/-- The program is exact for strict cuts with closed conflicts and for cuts along
sides with interior conflicts. Both cut rules give the same optimum when no
ending coordinate equals a starting coordinate of a different rectangle. -/
theorem ordinary_dp :
    ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      Packing c F (dp c F w) ∧ Slices (policy c) F (dp c F w) ∧
      weight w (dp c F w) = OPTg c (policy c) F w ∧
      ((∀ i ∈ F.ids, ∀ j ∈ F.ids, i ≠ j →
        ∀ d, endAt d (F.box i) ≠ startAt d (F.box j)) →
        weight w (dp c F w) = OPTg c boundary F w) := by
  sorry

/-! ## The clique LP -/

/-- A subset of input labels in which every two distinct members conflict. -/
def Clique (c : Convention) (F : Family) (A : Labels) : Prop :=
  A ⊆ F.ids ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ Apart c (F.box i) (F.box j)

/-- Capacity is tested on all cliques, including singletons. -/
def Feasible (c : Convention) (F : Family) (x : Weights F) : Prop :=
  Nonnegative x ∧ ∀ A, Clique c F A → weight x A ≤ 1

/-- The weighted objective of a fractional vector. -/
def objective {F : Family} (w x : Weights F) : ℝ :=
  ∑ i ∈ F.ids, extend w i * extend x i

/-- The rounding program uses an LP optimum for the weighted input. -/
def rounded : Solver := by sorry

/-- Theorem 3. The LP maximum is attained, is at most 2^18 times the integral
optimum, and is at most 2^18 times the weight of the returned packing. -/
theorem clique_lp :
    ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      Packing c F (rounded c F w) ∧
      ∃ x : Weights F, Feasible c F x ∧
        (∀ y : Weights F, Feasible c F y → objective w y ≤ objective w x) ∧
        objective w x ≤ (2:ℝ)^18 * OPT c F w ∧
        objective w x / (2:ℝ)^18 ≤ weight w (rounded c F w) := by
  sorry

/-- Corollary 33. Given any upper bound ω on clique size, assign nonnegative
weights to packings that cover every label to extent at least one, at total
cost at most 2^18 ω. -/
theorem fractional_coloring :
    ∀ c F, Valid c F → ∀ ω : ℕ, (∀ A, Clique c F A → A.card ≤ ω) →
      ∃ z : Labels → ℝ, (∀ A ∈ feasibleSets c F, 0 ≤ z A) ∧
        (∑ A ∈ feasibleSets c F, z A) ≤ (2:ℝ)^18 * ω ∧
        ∀ i ∈ F.ids, 1 ≤ ∑ A ∈ feasibleSets c F with i ∈ A, z A := by
  sorry

end Article
