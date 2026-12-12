module

public import LibraryChallenge
public import Net.Graph

@[expose] public section

/-!
# Exposed blocks, the bag forest, and replacement of cavity contents

A cell is named by its lower left vertex. The grid extends to infinity,
with (-3,-3) in the exterior of every family. Only finitely many cells can
belong to cavities. Connectivity means invariance under the specified
elementary moves, using arbitrary predicates.
-/
open Classical Finset PackingGrid
noncomputable section
namespace Faces

abbrev Cell := ℤ × ℤ

def axis (p : Cell) (a : Bool) : ℤ := if a then p.2 else p.1

def Near (p q : Cell) : Prop :=
  p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

def Step (p q : Cell) : Prop := Near p q ∧ (p.1 = q.1 ∨ p.2 = q.2)

def InBlock (D : Plane) (i : ℕ) (p : Cell) : Prop :=
  ∀ a, left D i a ≤ axis p a ∧ axis p a < right D i a

def Free (D : Plane) (I : IDs) (p : Cell) : Prop := ∀ i ∈ I, ¬ InBlock D i p

def Reach (D : Plane) (I : IDs) (p q : Cell) : Prop :=
  ∀ f : Cell → Prop, (∀ x y, Free D I x → Free D I y → Step x y → (f x ↔ f y)) →
    (f p ↔ f q)

def home : Cell := (-3,-3)

def Exterior (D : Plane) (I : IDs) : Set Cell := {p | Reach D I home p}

def Cavity (D : Plane) (I : IDs) (E : Set Cell) : Prop :=
  home ∉ E ∧ ∃ p, Free D I p ∧ E = {q | Reach D I p q}

def TouchCell (D : Plane) (i : ℕ) (q : Cell) : Prop :=
  ∃ p, InBlock D i p ∧ Near p q

def Borders (D : Plane) (i : ℕ) (E : Set Cell) : Prop :=
  ∃ q ∈ E, TouchCell D i q

def Exposed (D : Plane) (I : IDs) : Prop :=
  ∀ i ∈ I, Borders D i (Exterior D I)

def Inside (D : Plane) (i : ℕ) (E : Set Cell) : Prop :=
  ∀ p, InBlock D i p → p ∈ E

def AtSide (D : Plane) (i : ℕ) (d : Direction) (p : Cell) : Prop :=
  axis p d.1 = (if d.2 then left D i d.1 - 1 else right D i d.1) ∧
    left D i (!d.1) ≤ axis p (!d.1) ∧ axis p (!d.1) < right D i (!d.1)

def Marked (D : Plane) (I : IDs) (E : Set Cell) (p : Cell) : Prop :=
  p ∈ E ∧ ∃ q, Free D I q ∧ q ∉ E ∧ Near p q

def layer (D : Plane) (I : IDs) : IDs := I.filter fun i => Borders D i (Exterior D I)

structure Bag where
  core : IDs
  incoming : Option (ℕ × Direction)
  tier : ℕ

def port : Option (ℕ × Direction) → IDs
  | none => ∅
  | some (i,_) => {i}

def Bag.tuple (B : Bag) : IDs := B.core ∪ port B.incoming

/-- Room for a quadratic number of exceptional components in each round. -/
def bagBound : ℕ → ℕ
  | 0 => 2
  | t+1 => 128 * (bagBound t)^2

def Safe (D : Plane) (I : IDs) (u : Option (ℕ × Direction)) : Prop :=
  ∀ a d, u = some (a,d) → a ∉ I ∧ ∀ p, TouchCell D a p →
    ((∃ i ∈ I, InBlock D i p) ∨
      ∃ E, Cavity D (I ∪ port u) E ∧ p ∈ E) → AtSide D a d p

abbrev Forest := Finset Bag

structure Valid (D : Plane) (I : IDs) (t : ℕ) (F : Forest) : Prop where
  covers : ∀ i, i ∈ I ↔ ∃ B ∈ F, i ∈ B.core
  unique : ∀ B ∈ F, ∀ C ∈ F, ∀ i ∈ B.core, i ∈ C.core → B = C
  body : ∀ B ∈ F, B.core.Nonempty ∧ B.core.card ≤ bagBound t ∧
    B.tier < t ∧ B.tuple ⊆ I ∧ Safe D B.core B.incoming
  contacts : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → B.tier ≤ C.tier →
    ∀ i ∈ B.core, ∀ j ∈ C.core, Contact D i j →
      B.tier < C.tier ∧ ∃ d, B.incoming = some (j,d)
  cavities : ∀ E, Cavity D I E ↔ ∃ B ∈ F, Cavity D B.tuple E
  frame : ∀ B ∈ F, ∀ E, Cavity D B.tuple E → ∀ i ∈ I, Borders D i E → i ∈ B.tuple
  separated : ∀ B ∈ F, ∀ C ∈ F, ∀ E G, Cavity D B.tuple E → Cavity D C.tuple G →
    ∀ p ∈ E, ∀ q ∈ G, Near p q → B = C

  ports : ∀ B ∈ F, ∀ a d, B.incoming = some (a,d) → ∀ C ∈ F, a ∈ C.core →
    B.tier < C.tier

structure State where
  outside : IDs
  region : Set Cell
  permission : Cell → Option ℕ

def outer : State := ⟨∅, Set.univ, fun _ => none⟩

def State.Valid (D : Plane) (t : ℕ) (s : State) : Prop :=
  s = outer ∨ ((∀ i ∈ s.outside, Eligible D i) ∧ Packed D s.outside ∧
    Exposed D s.outside ∧ s.outside.card ≤ bagBound t + 1 ∧ Cavity D s.outside s.region)

def State.Allows (D : Plane) (s : State) (i : ℕ) : Prop :=
  Eligible D i ∧ Inside D i s.region ∧ (∀ j ∈ s.outside, ¬ Meets D i j) ∧
    ∀ p, InBlock D i p → Marked D s.outside s.region p → s.permission p = some i

structure Replacements (D : Plane) (I : IDs) (s : State) (t : ℕ) (F : Forest)
    (child : Bag → Set Cell → State) : Prop where
  layerExposed : Exposed D (layer D I)
  nonempty : I.Nonempty → (layer D I).Nonempty
  covered : ∀ i ∈ I, i ∉ layer D I → ∃ E, Cavity D (layer D I) E ∧ Inside D i E
  states : ∀ B ∈ F, ∀ E, Cavity D B.tuple E →
    (child B E).Valid D t ∧ (child B E).outside = B.tuple ∧
    (child B E).region = E ∧ E ⊂ s.region
  original : ∀ B ∈ F, ∀ E, Cavity D B.tuple E →
    ∀ i ∈ I, Inside D i E → (child B E).Allows D i
  fit : ∀ B ∈ F, ∀ E, Cavity D B.tuple E →
    ∀ i, (child B E).Allows D i → s.Allows D i ∧ ∀ j ∈ layer D I, ¬ Meets D i j
  siblings : ∀ B ∈ F, ∀ C ∈ F, ∀ E G, Cavity D B.tuple E → Cavity D C.tuple G → E ≠ G →
    ∀ i j, (child B E).Allows D i → (child C G).Allows D j → ¬ Meets D i j

structure Realized {b : ℕ} (A : Table b) (F : Forest) (rep : Bag → ℕ) : Prop where
  pool : ∀ B ∈ F, rep B ∈ A.pool
  core : ∀ B ∈ F, ∀ i, i ∈ B.core ↔ ∃ k, i = A.slot (rep B) k
  incoming : ∀ B ∈ F, A.incoming (rep B) = B.incoming
  placement : ∀ B ∈ F, ∀ r, A.Alternative (rep B) r →
    ∀ i ∈ A.labels r, (∃ k, i = A.slot r k) ∨
      ∃ E, Cavity A.plane B.tuple E ∧ Inside A.plane i E

def BagTheorem : Prop :=
  ∀ (D : Plane) (I : IDs) (rank : ℕ → ℕ) (t : ℕ),
  (∀ i ∈ I, Eligible D i) → Packed D I → Exposed D I →
  Net.Ranking (Contact D) I rank t → ∃ F, Valid D I t F

def ReplacementTheorem : Prop :=
  ∀ (D : Plane) (I : IDs) (s : State) (t : ℕ) (F : Forest),
  s.Valid D t → (∀ i ∈ I, s.Allows D i) → Packed D I → Valid D (layer D I) t F →
  ∃ child, Replacements D I s t F child

def LayoutTheorem : Prop :=
  ∀ {b : ℕ} (A : Table b) (g : ℕ) (I : IDs) (t : ℕ) (F : Forest) (rep : Bag → ℕ),
  A.Valid g → (∀ i ∈ I, Eligible A.plane i) → Packed A.plane I →
  Valid A.plane I t F → Realized A F rep → ∃ tier, A.Layout t (F.image rep) tier

def IncomingTheorem : Prop :=
  ∀ (D : Plane) (B : Bag) (a : ℕ) (d : Direction) (i : ℕ),
  Eligible D a → Eligible D i → ¬ Meets D a i →
  Safe D B.core B.incoming → B.incoming = some (a,d) →
  (i ∈ B.core ∨ ∃ E, Cavity D B.tuple E ∧ Inside D i E) →
  Contact D a i → SideToward D a i d

def SizeTheorem : Prop :=
  ∀ (D : Plane) (I : IDs), (∀ i ∈ I, Eligible D i) → Packed D I →
    (∃ L : Finset (Set Cell), (∀ E, E ∈ L ↔ Cavity D I E) ∧ L.card ≤ (2 * I.card + 1)^2) ∧
    ∀ E, Cavity D I E → E.Finite ∧
      ∃ P : Finset Cell, (∀ p, p ∈ P ↔ Marked D I E p) ∧ P.card ≤ 16 * I.card

def FaceTheorem : Prop :=
  BagTheorem ∧ ReplacementTheorem ∧ LayoutTheorem ∧ IncomingTheorem ∧ SizeTheorem

end Faces
