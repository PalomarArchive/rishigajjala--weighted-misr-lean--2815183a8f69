module

public import Layer.Model
public import Library.Rank
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# The bounded-ranking layer algorithm

All choices use finite sets generated from the input. A table of states
is filled once in increasing order of strict region inclusion. The
table stores one actual answer for each attained pair of integer totals.
The only calls to the supplied solver are in `Instance.offer`.
-/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false

structure Instance where
  plane : Plane
  input : IDs
  profit : Profits
  g : ℕ
  J : ℕ
  t : ℕ

abbrev Cache := State → Finset IDs

def names (U : IDs) (n : ℕ) := Fintype.piFinset (fun _ : Fin n => U)

def core {b : ℕ} (v : Fin b → ℕ) : IDs := univ.image v

def options {α : Type*} (S : Finset α) : Finset (Option α) := insert none (S.image some)

/-- The southwest extreme cell of each cavity uses a pair of block ends. -/
def chambers (D : Plane) (T : IDs) : Finset (Set Cell) :=
  let face (p : ℕ × ℕ) := {q | Reach D T (right D p.1 false,right D p.2 true) q}
  ((T ×ˢ T).image face).filter (Cavity D T)

def cells (D : Plane) : Finset Cell :=
  let strip (a : Bool) := Finset.Icc (-2 : ℤ) (4 * ((D.anchor a).card : ℤ) + 2)
  strip false ×ˢ strip true

def marks (D : Plane) (T : IDs) (E : Set Cell) :=
  (cells D).filter (Marked D T E)

def permitted (P : Finset Cell) (f : ↥P → Option ℕ) (p : Cell) : Option ℕ :=
  if hp : p ∈ P then f ⟨p,hp⟩ else none

def cavityStates (D : Plane) (U T : IDs) (E : Set Cell) : Finset State :=
  let P := marks D T E
  (Fintype.piFinset fun _ : ↥P => options U).image fun f => ⟨T,E,permitted P f⟩

def Instance.width (A : Instance) := bagBound A.t

/-- Only nonempty tuples have cavities. Repetition pads the slots. -/
def Instance.states (A : Instance) : Finset State :=
  insert outer (((names A.input (A.width+1)).biUnion fun v =>
    (chambers A.plane (core v)).biUnion (cavityStates A.plane A.input (core v))).filter
      (State.Valid A.plane A.t))

def Instance.level (A : Instance) (s : State) :=
  (A.states.filter fun c => c.region ⊂ s.region).card

def Instance.allowed (A : Instance) (s : State) :=
  A.input.filter (State.Allows A.plane s)

def Instance.admissible (A : Instance) (s : State) (I : IDs) :=
  I ⊆ A.allowed s ∧ Packed A.plane I

def Instance.designations (A : Instance) (prev : Cache) (s : State) : Finset IDs :=
  (insert ∅ ((A.states.filter fun c => c.region ⊂ s.region).biUnion prev)).filter
    (A.admissible s)

def Instance.available (A : Instance) (s : State) (X : IDs) : IDs :=
  (A.allowed s).filter fun i => ∀ j ∈ X, ¬ Meets A.plane i j

/-- For one specific tuple, take every cavity answer under every
permission assignment. Empty fillings are always available. -/
def Instance.menu (A : Instance) (prev : Cache) (s : State) (T : IDs) (E : Set Cell) :
    Finset IDs :=
  insert ∅ ((A.states.filter fun c =>
    c.outside = T ∧ c.region = E ∧ c.region ⊂ s.region).biUnion prev)

def combinations {α : Type*} (S : Finset α) (choices : α → Finset IDs) : Finset IDs :=
  (Fintype.piFinset (fun a : ↥S => choices a.val)).image (fun f => univ.biUnion f)

structure Record (b : ℕ) where
  slot : Fin b → ℕ
  incoming : Option (ℕ × Direction)
  labels : IDs
  deriving Inhabited

variable {b : ℕ}

def Record.tuple (r : Record b) : IDs := core r.slot ∪ port r.incoming

/-- A direct side test suffices. The record need not have been found by
a particular decomposition. -/
def Record.valid (D : Plane) (pool : IDs) (r : Record b) : Prop :=
  r.labels ⊆ pool ∧ Packed D r.labels ∧ core r.slot ⊆ r.labels ∧
    (∀ a d, r.incoming = some (a,d) → Eligible D a ∧
      ∀ i ∈ r.labels, ¬ Meets D a i ∧ (Contact D a i → SideToward D a i d)) ∧
    ∀ i ∈ r.labels, i ∈ core r.slot ∨ ∃ E, Cavity D r.tuple E ∧ Inside D i E

def Instance.records (A : Instance) (prev : Cache) (s : State) (X : IDs) :
    Finset (Record A.width) :=
  let ports := options (A.input ×ˢ (univ : Finset Direction))
  ((names A.input A.width ×ˢ ports).biUnion fun c =>
    let T := core c.1 ∪ port c.2
    (combinations (chambers A.plane T) (A.menu prev s T)).image
      fun Y => (⟨c.1,c.2,core c.1 ∪ Y⟩ : Record A.width)).filter
        (Record.valid A.plane (A.available s X))

abbrev Block := Bool → ℤ × ℤ
abbrev Key (b : ℕ) := (Fin b → Block) × Option (Block × Direction) × (Bool → ℕ)

def block (D : Plane) (i : ℕ) : Block := fun a => (left D i a, right D i a)

/-- The drawing and the totals suffice. The key need not remember
which of the tuple's cavities were used. -/
def key (D : Plane) (w : Profits) (r : Record b) : Key b :=
  (fun k => block D (r.slot k), r.incoming.map fun s => (block D s.1,s.2),
    fun q => total w q r.labels)

def number {α : Type*} (S : Finset α) (x : α) :=
  if h : x ∈ S then (S.equivFin ⟨x,h⟩).val else S.card

def look {α : Type*} [Inhabited α] (S : Finset α) (n : ℕ) :=
  if h : n < S.card then (S.equivFin.symm ⟨n,h⟩).val else default

def table (D : Plane) (w : Profits) (pool : IDs) (R : Finset (Record b)) : Table b :=
  { plane := D
    allowed := pool
    pool := range R.card
    labels := fun i => (look R i).labels
    slot := fun i => (look R i).slot
    key := fun i => number (R.image (key D w)) (key D w (look R i))
    incoming := fun i => (look R i).incoming
    value := w }

def Instance.library (A : Instance) (prev : Cache) (s : State) (X : IDs) :=
  table A.plane A.profit (A.available s X) (A.records prev s X)

/-- One record of maximum incoming threshold in each code class. -/
def winner (T : Table b) (S : IDs) (z : Table.Codes b S.card) : ℕ :=
  let fiber := T.pool.filter fun i => T.code S i = z
  if h : fiber.Nonempty then (exists_max_image fiber T.limit h).choose else 0

def winners (T : Table b) (S : IDs) := (T.pool.image (T.code S)).image (winner T S)

def listed (T : Table b) : ℕ → IDs
  | 0 => ∅
  | i+1 => let S := listed T i; S ∪ (winners T S).biUnion T.labels

def Instance.short (A : Instance) (prev : Cache) (s : State) (X : IDs) :=
  listed (A.library prev s X) A.t

def capacity (g : ℕ) := (2*(g+1))^2

def keyBound (g J t : ℕ) :=
  let B := (4*g+5)^4
  B^(bagBound t) * ((B*4+1) * (capacity g * J + 1)^2)

def growth (g J t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => let m := growth g J t i
           m + keyBound g J t * (m+1)^(4 * bagBound t) * capacity g

def listBound (g J t : ℕ) := growth g J t t

/-- On valid inputs the test always succeeds. It explicitly bounds
the size of every solver invocation. -/
def Instance.offer (A : Instance) (f : Solver) (prev : Cache) (s : State) (X : IDs) :
    Finset IDs :=
  let S := A.short prev s X
  if S ⊆ A.input ∧ S.card ≤ listBound A.g A.J A.t then
    (f S).image fun I => X ∪ I
  else ∅

def totals (w : Profits) (I : IDs) : Bool → ℕ := fun q => total w q I

def retain (w : Profits) (L : Finset IDs) : Finset IDs :=
  (L.image (totals w)).image fun z =>
    let same := L.filter fun I => totals w I = z
    if h : same.Nonempty then h.choose else ∅

def Instance.update (A : Instance) (f : Solver) (prev : Cache) (s : State) : Finset IDs :=
  retain A.profit (insert ∅ ((A.designations prev s).biUnion (A.offer f prev s)))

def Instance.entries (A : Instance) (f : Solver) : ℕ → Cache
  | 0 => fun _ => ∅
  | k+1 =>
    let prev := A.entries f k
    fun s => if s ∈ A.states ∧ A.level s = k then A.update f prev s else prev s

def compute (D : Plane) (U : IDs) (w : Profits) (g J t : ℕ) (f : Solver) : Finset IDs :=
  let A : Instance := ⟨D,U,w,g,J,t⟩
  A.entries f (A.states.card + 1) outer

end Layer
