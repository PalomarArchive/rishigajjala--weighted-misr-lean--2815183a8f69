module

public import Support

@[expose] public section

/-!
# Horizontal partition of a small box

The hypotheses describe the local grid, its hierarchy of vertical bands,
and the current and lighter members of the comparison packing. A result
records the regions reserved for lighter calls, the regions omitted for
lack of an anchor, the tests, and the horizontal support boxes.

At a support box the witness family is allowed to extend through the
vertical walls or to meet only part of the vertical range. This is needed
both for witnesses hit by cheap cuts and for full-width current rectangles.
-/

noncomputable section
open Classical Finset CutCount
namespace Bands

def Stab (A : Finset ℝ) (I : Span) := ∃ z ∈ A, I.hit z

def Ends (G : Finset ℝ) (I : Span) := I.lo ∈ G ∧ I.hi ∈ G

def OnGrid (gx gy : Finset ℝ) (P : Box) := Ends gx P.X ∧ Ends gy P.Y

def Overlap (I J : Span) := ∃ x, I.hit x ∧ J.hit x

/-- A nonleaf can be cut into at most D children by at most D lines.
The last clause gives the only use made of coverage up to these cuts. -/
structure Split (D : ℕ) (bands : Finset Span) (rank : Span → ℕ)
    (ay : Finset ℝ) (Y : Span) (C : Finset Span) (lines : Finset ℝ) : Prop where
  count : C.card ≤ D
  line_count : lines.card ≤ D
  internal : ∀ y ∈ lines, y ∈ ay ∧ Y.hit y
  child : ∀ J ∈ C, J ∈ bands ∧ J.within Y ∧ rank J < rank Y
  separated : ∀ I ∈ C, ∀ J ∈ C, Overlap I J → I = J
  cover : ∀ I : Span, I.within Y →
    (∃ y ∈ lines, I.hit y) ∨ ∃ J ∈ C, I.within J

structure Hierarchy (D : ℕ) (bands : Finset Span) (rank : Span → ℕ)
    (ay : Finset ℝ) (root : Span) : Prop where
  start : root ∈ bands
  levels : ∀ I ∈ bands, rank I ≤ D
  rank_pos : ∀ I ∈ bands, 0 < rank I
  publicEnds : ∀ I ∈ bands, Ends ay I
  laminar : ∀ I ∈ bands, ∀ J ∈ bands, Overlap I J →
    I.within J ∨ J.within I
  split : ∀ I ∈ bands, Stab ay I →
    ∃ C lines, Split D bands rank ay I C lines

structure Problem where
  Q : Box
  rect : ℕ → Box
  w : ℕ → ℝ
  heavy : Finset ℕ
  light : Finset ℕ
  gx : Finset ℝ
  gy : Finset ℝ
  ax : Finset ℝ
  ay : Finset ℝ
  bands : Finset Span
  rank : Span → ℕ
  D : ℕ
  cap : ℝ

def Problem.L (B : Problem) : ℝ := (B.D : ℝ)^4

structure Valid (B : Problem) : Prop where
  large : 262144 ≤ B.D
  room : 4 * B.heavy.card < 2^(B.D-4)
  present : B.heavy.Nonempty
  distinct : Disjoint B.heavy B.light
  positive : ∀ i ∈ B.heavy ∪ B.light, 0 < B.w i
  pack : ∀ i ∈ B.heavy ∪ B.light, ∀ j ∈ B.heavy ∪ B.light,
    (B.rect i).meets (B.rect j) → i = j
  fit : ∀ i ∈ B.heavy ∪ B.light, (B.rect i).within B.Q
  global : ∀ i ∈ B.heavy, Ends B.gx (B.rect i).X
  localX : B.ax ⊆ B.gx
  localY : B.ay ⊆ B.gy
  walls : Ends B.ax B.Q.X
  tree : Hierarchy B.D B.bands B.rank B.ay B.Q.Y
  anchors : ∀ i ∈ B.heavy, Stab B.ax (B.rect i).X ∧ Stab B.ay (B.rect i).Y
  cap_nonneg : 0 ≤ B.cap
  light_cap : ∀ i ∈ B.light, B.w i ≤ B.cap
  gapX : ∀ I : Span, I.within B.Q.X → ¬Stab B.ax I →
    (∑ i ∈ B.light with (B.rect i).X.within I, B.w i) ≤ B.cap
  gapY : ∀ I : Span, I.within B.Q.Y → ¬Stab B.ay I →
    (∑ i ∈ B.light with (B.rect i).Y.within I, B.w i) ≤ B.cap

/-- A nonpublic wall borders a current rectangle of at least this height. -/
structure Walls (B : Problem) (P : Box) : Prop where
  left : P.X.lo ∈ B.ax ∨
    ∃ i ∈ B.heavy, (B.rect i).X.hi = P.X.lo ∧ P.Y.within (B.rect i).Y
  right : P.X.hi ∈ B.ax ∨
    ∃ i ∈ B.heavy, (B.rect i).X.lo = P.X.hi ∧ P.Y.within (B.rect i).Y

structure Reserved (B : Problem) (P : Box) : Prop where
  fit : P.within B.Q
  grid : OnGrid B.gx B.gy P
  band : P.Y ∈ B.bands
  anchors : Stab B.ax P.X ∧ Stab B.ay P.Y
  avoids : ∀ i ∈ B.heavy, ¬(B.rect i).meets P
  walls : Walls B P

structure Test where
  box : Box
  members : Finset ℕ
  cuts : Finset ℝ

def Test.hits (T : Test) (B : Problem) (i : ℕ) :=
  i ∈ T.members ∧ ∃ z ∈ T.cuts, (B.rect i).X.hit z

structure Cheap (B : Problem) (T : Test) : Prop where
  fit : T.box.within B.Q
  sub : T.members ⊆ B.light
  inside : ∀ i ∈ T.members, (B.rect i).within T.box
  count : T.cuts.card ≤ 2
  cheap : ∀ z ∈ T.cuts, B.L * (∑ i ∈ T.members with (B.rect i).X.hit z, B.w i)
    ≤ ∑ i ∈ T.members, B.w i

structure Costly (B : Problem) (P : HSupport) : Prop where
  fit : P.box.within B.Q
  grid : OnGrid B.gx B.gy P.box
  cap : P.cap = B.cap
  sub : P.members ⊆ B.heavy ∪ B.light
  meets : ∀ i ∈ P.members, Overlap (B.rect i).Y P.box.Y
  count : P.lines.card ≤ B.D
  lines : ∀ y ∈ P.lines, y ∈ B.ay ∧ P.box.Y.hit y
  anchors : P.anchor = B.ax.filter P.box.X.hit
  costly : ∀ z ∈ P.anchor, (∑ i ∈ P.members, B.w i) <
    B.L * (∑ i ∈ P.members with (B.rect i).X.hit z, B.w i)

structure Result where
  terminal : Finset Box
  omitted : Finset Box
  tests : Finset Test
  support : Finset HSupport

def Result.drop (R : Result) (B : Problem) := B.light.filter fun i =>
  (∃ P ∈ R.omitted, (B.rect i).within P) ∨ ∃ T ∈ R.tests, T.hits B i

def Result.marked (R : Result) (B : Problem) := B.light.filter fun i =>
  ∃ P ∈ R.support, P.marks (B.rect i)

def Result.size (R : Result) := R.terminal.card + R.omitted.card + R.support.card

structure Certified (B : Problem) (R : Result) : Prop where
  reserved : ∀ P ∈ R.terminal, Reserved B P
  separate : ∀ P ∈ R.terminal, ∀ Q ∈ R.terminal, P.meets Q → P = Q
  omissions : ∀ P ∈ R.omitted, P.within B.Q ∧ (¬Stab B.ax P.X ∨ ¬Stab B.ay P.Y)
  tests : ∀ T ∈ R.tests, Cheap B T
  support : ∀ P ∈ R.support, Costly B P
  cover : ∀ i ∈ B.light, (∃ P ∈ R.terminal, (B.rect i).within P) ∨
    i ∈ R.drop B ∨ i ∈ R.marked B
  size : R.size ≤ B.heavy.card * B.D^4
  test_count : ∀ i, (R.tests.filter (fun T => i ∈ T.members)).card ≤ 2 * B.D
  depth : ∀ x y, (R.support.filter (fun P => P.box.hit x y)).card ≤ B.D
  direct : (∑ i ∈ R.drop B, B.w i) ≤
    (4 * B.D / B.L) * (∑ i ∈ B.light, B.w i) + B.heavy.card * B.L * B.cap

def PartitionTheorem : Prop :=
  ∀ (B : Problem), Valid B → ∃ R : Result, Certified B R

end Bands
