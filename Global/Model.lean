module

public import Bands.Core
public import Double.Challenge

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

abbrev IDSet := Finset ℕ
abbrev Atom := Finset ℕ

structure Cloud where
  atoms : Finset Atom
  x : Atom → ℝ
  y : Atom → ℝ
  price : Atom → ℝ

def Cloud.inside (C : Cloud) (Q : Box) := C.atoms.filter fun u => Q.hit (C.x u) (C.y u)
def Cloud.mass (C : Cloud) (Q : Box) := ∑ u ∈ C.inside Q, C.price u
def Cloud.total (C : Cloud) := ∑ u ∈ C.atoms, C.price u
def Cloud.turn (C : Cloud) : Cloud := {C with x := C.y, y := C.x}

structure Scale where
  α : ℝ
  D : ℕ
  T : ℕ

def Scale.L (a : Scale) : ℝ := (a.D : ℝ)^4
def Scale.Γ (a : Scale) : ℝ := a.L^8
def Scale.g (a : Scale) : ℕ := 2 + (a.D^32)^(a.T+2)
def Scale.k (a : Scale) : ℕ := 32*(a.T+3)+1

structure Scale.Valid (a : Scale) (n : ℕ) : Prop where
  pos : 0 < a.α
  small : a.α ≤ 1/20
  large : 262144 ≤ a.D
  ratio : 100 ≤ (a.D : ℝ) * a.α
  avg : 1 ≤ (a.T : ℝ) * a.α
  branch : a.k ≤ a.D
  room : 4*n < 2^(a.D-4)
  groups : (n : ℝ) < 2^(a.D-4) * a.α

structure Board where
  labels : IDSet
  rect : ℕ → Box
  w : ℕ → ℝ
  gridX : Finset ℝ
  gridY : Finset ℝ
  outer : Box
  cloud : Cloud
  scale : Scale

def Board.turn (A : Board) : Board :=
  {A with
    rect := fun i => (A.rect i).turn
    gridX := A.gridY
    gridY := A.gridX
    outer := A.outer.turn
    cloud := A.cloud.turn}

def Board.grid (A : Board) := OnGrid A.gridX A.gridY
def Board.W (A : Board) (F : IDSet) := ∑ i ∈ F, A.w i
def Board.slice (A : Board) (F : IDSet) (Q : Box) := F.filter (fun i => (A.rect i).within Q)
def Board.apart (A : Board) (F : IDSet) :=
  ∀ i ∈ F, ∀ j ∈ F, (A.rect i).meets (A.rect j) → i = j

structure Board.Packing (A : Board) (F : IDSet) (Q : Box) : Prop where
  sub : F ⊆ A.labels
  fit : ∀ i ∈ F, (A.rect i).within Q
  disjoint : A.apart F

structure Board.Valid (A : Board) : Prop where
  scales : A.scale.Valid A.labels.card
  weights : ∀ i ∈ A.labels, 0 < A.w i
  input : ∀ i ∈ A.labels, (A.rect i).within A.outer ∧ A.grid (A.rect i)
  enclosing : A.grid A.outer
  mass : ∀ u ∈ A.cloud.atoms, 0 ≤ A.cloud.price u
  coords : ∀ u ∈ A.cloud.atoms, A.cloud.x u ∈ A.gridX ∧ A.cloud.y u ∈ A.gridY
  cover : ∀ i ∈ A.labels, A.w i ≤ A.cloud.mass (A.rect i)

/-- Assign groups starting at 1 for the lightest. Group 0 is omitted. -/
structure Trial where
  tag : ℕ → ℕ
  lower : ℕ → ℝ
  upper : ℕ → ℝ

def Trial.cap (B : Trial) (a : Scale) (j : ℕ) := B.lower j / a.Γ
def Trial.left (B : Trial) (j : ℕ) (i : ℕ) := 0 < B.tag i ∧ B.tag i ≤ j
def Trial.current (B : Trial) (j : ℕ) (F : IDSet) := F.filter (fun i => B.tag i = j)
def Trial.later (B : Trial) (j : ℕ) (F : IDSet) := F.filter (fun i => B.tag i ≠ j)

structure Trial.Valid (A : Board) (B : Trial) : Prop where
  range : ∀ i ∈ A.labels, B.tag i ≤ A.scale.D
  positive : ∀ j, 0 < B.lower j
  ordered : ∀ j, B.lower j ≤ B.upper j
  spread : ∀ j, B.upper j ≤ A.scale.Γ^A.scale.T * B.lower j
  interval : ∀ i ∈ A.labels, 0 < B.tag i →
    B.lower (B.tag i) ≤ A.w i ∧ A.w i ≤ B.upper (B.tag i)
  light : ∀ j i, i ∈ A.labels → 0 < B.tag i → B.tag i < j →
    A.w i ≤ B.cap A.scale j

def Small (A : Board) (B : Trial) (j : ℕ) (Q : Box) :=
  A.cloud.mass Q ≤ A.scale.Γ * B.upper j

structure Coarse where
  ax : Finset ℝ
  ay : Finset ℝ
  bands : Finset Span
  rank : Span → ℕ

structure Coarse.Valid (A : Board) (B : Trial) (j : ℕ) (Q : Box) (Z : Coarse) : Prop where
  localX : Z.ax ⊆ A.gridX
  localY : Z.ay ⊆ A.gridY
  walls : Ends Z.ax Q.X
  sizeX : Z.ax.card ≤ A.scale.g
  sizeY : Z.ay.card ≤ A.scale.g
  height : ∀ Y ∈ Z.bands, Z.rank Y ≤ A.scale.k
  nested : ∀ I ∈ Z.bands, ∀ J ∈ Z.bands, I.within J → I ≠ J → Z.rank I < Z.rank J
  tree : Hierarchy A.scale.D Z.bands Z.rank Z.ay Q.Y
  gapX : ∀ I : Span, I.within Q.X → ¬Stab Z.ax I →
    A.cloud.mass ⟨I,Q.Y⟩ ≤ B.cap A.scale j
  gapY : ∀ I : Span, I.within Q.Y → ¬Stab Z.ay I →
    A.cloud.mass ⟨Q.X,I⟩ ≤ B.cap A.scale j

def Coarse.ordinary (A : Board) (B : Trial) (j : ℕ) (Q : Box) (i : ℕ) :=
  i ∈ A.labels ∧ B.tag i = j ∧ (A.rect i).within Q

def Coarse.publicBox (A : Board) (Z : Coarse) (Q P : Box) :=
  P.within Q ∧ A.grid P ∧ P.Y ∈ Z.bands ∧ Stab Z.ax P.X ∧ Stab Z.ay P.Y

def Coarse.problem (A : Board) (B : Trial) (j : ℕ) (Q : Box) (Z : Coarse)
    (F : IDSet) : Bands.Problem :=
  ⟨Q,A.rect,A.w,B.current j F,B.later j F,A.gridX,A.gridY,Z.ax,Z.ay,
    Z.bands,Z.rank,A.scale.D,B.cap A.scale j⟩

/-- The external packing includes all possible witnesses. -/
structure Call (A : Board) (B : Trial) (F : IDSet) (j r : ℕ) (Q : Box) (U : IDSet) : Prop where
  grid : A.grid Q
  sub : Q.within A.outer
  labels : U ⊆ F
  fit : ∀ i ∈ U, (A.rect i).within Q
  pending : ∀ i ∈ U, B.left j i
  steps : U.card < 2^r

abbrev Value := ℕ → Box → ℝ

structure LocalBound (A : Board) (B : Trial) (v : Value) (j : ℕ) (Q : Box)
    (Z : Coarse) : Prop where
  pass : ∀ F : IDSet, F ⊆ A.labels → A.apart F → (∀ i ∈ F, (A.rect i).within Q) →
    (∀ i ∈ F, B.left j i) → (B.current j F).Nonempty → ∀ C : Finset Box,
    Pieces Q C → (∀ P ∈ C, Reserved (Z.problem A B j Q F) P) →
    (1-2*A.scale.α)*A.W (B.current j F) + (∑ P ∈ C, v (j-1) P) ≤ v j Q

/-- Inequalities used by the two comparisons. The table can combine up
to four disjoint subboxes. We use this operation only for guillotine splits. -/
structure Bellman (A : Board) (B : Trial) (v : Value) : Prop where
  nn : ∀ j, j ≤ A.scale.D → ∀ Q, A.grid Q → Q.within A.outer → 0 ≤ v j Q
  skip : ∀ j, 0 < j → j ≤ A.scale.D → ∀ Q, A.grid Q → Q.within A.outer →
    v (j-1) Q ≤ v j Q
  split : ∀ j, 0 < j → j ≤ A.scale.D → ∀ Q, A.grid Q → Q.within A.outer →
    ∀ C : Finset Box, Pieces Q C → C.card ≤ 4 → (∀ P ∈ C, A.grid P) →
    (∑ P ∈ C, v j P) ≤ v j Q
  small : ∀ j, 0 < j → j ≤ A.scale.D → ∀ Q, A.grid Q → Q.within A.outer →
    Small A B j Q → ∃ Z, Coarse.Valid A B j Q Z ∧ LocalBound A B v j Q Z

end GridMW
