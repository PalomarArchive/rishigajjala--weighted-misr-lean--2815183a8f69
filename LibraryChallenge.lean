module

public import GridChallenge

@[expose] public section

/-!
# Representative selection for a layer of a packing

A record has a fixed number of core slots, padded by repetition. It also
contains the actual labels in the chosen fillings. A key specifies the core
blocks, the incoming block and its side if present, the cavities and both
integer totals. A label is always an actual input rectangle.

The geometric hypotheses on comparisons are in Layout. They specify the
possible contacts of alternative fillings between bags. No packing of
alternative records and no preservation of endpoint orders is assumed.
-/
open Classical Finset
noncomputable section
namespace PackingGrid

abbrev Direction := Bool × Bool

def firstEnd (D : Plane) (x : ℕ) (d : Direction) : ℝ :=
  if d.2 then -(D.rect x d.1).hi else (D.rect x d.1).lo

def lastEnd (D : Plane) (x : ℕ) (d : Direction) : ℝ :=
  if d.2 then -(D.rect x d.1).lo else (D.rect x d.1).hi

def SameBlock (D : Plane) (x y : ℕ) : Prop :=
  ∀ a, left D x a = left D y a ∧ right D x a = right D y a

def SideToward (D : Plane) (a x : ℕ) (d : Direction) : Prop :=
  if d.2 then OnSide D x a d.1 else OnSide D a x d.1

structure Table (b : ℕ) where
  plane : Plane
  allowed : IDs
  pool : IDs
  labels : ℕ → IDs
  slot : ℕ → Fin b → ℕ
  key : ℕ → ℕ
  incoming : ℕ → Option (ℕ × Direction)
  value : Bool → ℕ → ℕ

namespace Table
variable {b : ℕ} (A : Table b)

def total (q : Bool) (r : ℕ) : ℕ := ∑ i ∈ A.labels r, A.value q i

def limit (r : ℕ) : ℝ :=
  match A.incoming r with
  | none => 0
  | some (a,d) => lastEnd A.plane a d

def Alternative (r s : ℕ) : Prop := s ∈ A.pool ∧ A.key s = A.key r

structure Valid (g : ℕ) : Prop where
  grid : ∀ a, (A.plane.anchor a).card ≤ g
  allowedLabel : ∀ r ∈ A.pool, A.labels r ⊆ A.allowed
  eligible : ∀ r ∈ A.pool, ∀ i ∈ A.labels r, Eligible A.plane i
  packing : ∀ r ∈ A.pool, Packed A.plane (A.labels r)
  slotMem : ∀ r ∈ A.pool, ∀ k, A.slot r k ∈ A.labels r
  incomingTest : ∀ r ∈ A.pool, ∀ a d, A.incoming r = some (a,d) →
    Eligible A.plane a ∧ ∀ x ∈ A.labels r, ¬ Meets A.plane a x ∧
      (Contact A.plane a x → SideToward A.plane a x d)
  slots : ∀ r ∈ A.pool, ∀ s, A.Alternative r s →
    ∀ k, SameBlock A.plane (A.slot r k) (A.slot s k)
  ports : ∀ r ∈ A.pool, ∀ s, A.Alternative r s →
    ∀ a d, A.incoming r = some (a,d) →
      ∃ a', A.incoming s = some (a',d) ∧ SameBlock A.plane a a'
  totals : ∀ r ∈ A.pool, ∀ s, A.Alternative r s → ∀ q, A.total q s = A.total q r

/-- One integer per slot and direction. Equality is deliberately on the
non-strict side of the endpoint test for disjoint open intervals. -/
def rank (S : IDs) (r : ℕ) (k : Fin b) (d : Direction) : ℕ :=
  (S.filter fun x => firstEnd A.plane x d < lastEnd A.plane (A.slot r k) d).card

def Represents (S : IDs) (r u : ℕ) : Prop :=
  A.Alternative r u ∧ A.limit r ≤ A.limit u ∧
    ∀ k d, A.rank S r k d = A.rank S u k d

def nextSize (g s : ℕ) : ℕ :=
  s + (A.pool.image A.key).card * (s+1)^(4*b) * (2*(g+1))^2

def sizeBound (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => A.nextSize g (sizeBound g h)

structure Step (g : ℕ) (S S' : IDs) : Prop where
  grows : S ⊆ S'
  legal : S' ⊆ A.allowed
  small : S'.card ≤ A.nextSize g S.card
  covers : ∀ r ∈ A.pool, ∃ u, A.Represents S r u ∧ A.labels u ⊆ S'

def Run (g h : ℕ) (S : ℕ → IDs) : Prop :=
  S 0 = ∅ ∧ ∀ t < h, A.Step g (S t) (S (t+1))

/-- The index of each bag starts at zero at the leaves. A contact
between two different bags can only go to the designated incoming slot.
This is a condition on *closed blocks*, before the actual side test. -/
structure Layout (h : ℕ) (B : IDs) (tier : ℕ → ℕ) : Prop where
  pool : B ⊆ A.pool
  depth : ∀ r ∈ B, tier r < h
  contacts : ∀ r ∈ B, ∀ s ∈ B, r ≠ s → tier r ≤ tier s →
    ∀ u, A.Alternative r u → ∀ v, A.Alternative s v →
    ∀ x ∈ A.labels u, ∀ y ∈ A.labels v, Contact A.plane x y →
      tier r < tier s ∧ ∃ k d, y = A.slot v k ∧ A.incoming r = some (A.slot s k,d)

def Covers (F B : IDs) : Prop :=
  ∃ I ⊆ F, Packed A.plane I ∧ ∀ q, (∑ i ∈ I, A.value q i) = ∑ r ∈ B, A.total q r

end Table

def RepresentativeTheorem : Prop :=
  ∀ {b : ℕ} (A : Table b) (g h : ℕ), A.Valid g →
    (∃ S, A.Run g h S) ∧
    ∀ S, A.Run g h S → (S h).card ≤ A.sizeBound g h ∧ S h ⊆ A.allowed ∧
      ∀ B tier, A.Layout h B tier → A.Covers (S h) B

end PackingGrid
