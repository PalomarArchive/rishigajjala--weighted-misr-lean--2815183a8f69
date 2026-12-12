module

public import Global.Model
public import Mathlib.Data.Finset.Powerset

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-- All boxes on a fixed public grid, independent of the optimum. -/
def intervals (X : Finset ℝ) : Finset Span :=
  X.biUnion fun x => X.biUnion fun y => if lt : x < y then {⟨x,y,lt⟩} else ∅

def Board.boxes (A : Board) : Finset Box :=
  (intervals A.gridX).biUnion fun x => (intervals A.gridY).image (Box.mk x)

def Board.inner (A : Board) (Q : Box) := A.boxes.filter fun P => P.within Q
def Board.size (A : Board) (Q : Box) := (A.inner Q).card

def Board.splits (A : Board) (Q : Box) :=
  (range 5).biUnion fun k => (A.boxes.powersetCard k).filter fun C =>
    Pieces Q C ∧ Q ∉ C

abbrev Stage := Box → IDSet
abbrev Menu := Board → Trial → ℕ → Box → Stage → Finset IDSet

structure Legal (A : Board) (B : Trial) (j : ℕ) (Q : Box) (I : IDSet)
    : Prop extends A.Packing I Q where
  tags : ∀ i ∈ I, B.left j i

def Stored (A : Board) (B : Trial) (j : ℕ) (old : Stage) :=
  ∀ P, A.grid P → P.within A.outer → Legal A B j P (old P)

/-- Behavior required of the local packing algorithm on a small box. -/
structure Offered (A : Board) (B : Trial) (j : ℕ) (Q : Box) (old : Stage)
    (L : Finset IDSet) : Prop where
  legal : ∀ I ∈ L, Legal A B j Q I
  choice : ∃ Z, Coarse.Valid A B j Q Z ∧
    ∀ F : IDSet, F ⊆ A.labels → A.apart F → (∀ i ∈ F, (A.rect i).within Q) →
      (∀ i ∈ F, B.left j i) → (B.current j F).Nonempty → ∀ C : Finset Box,
      Pieces Q C → (∀ P ∈ C, Reserved (Z.problem A B j Q F) P) →
      ∃ I ∈ L, (1-2*A.scale.α)*A.W (B.current j F) +
        (∑ P ∈ C, A.W (old P)) ≤ A.W I

def MenuCorrect (f : Menu) : Prop :=
  ∀ {A : Board} {B : Trial} {j : ℕ} {Q : Box} {old : Stage},
    A.Valid → B.Valid A → 0 < j → j ≤ A.scale.D → A.grid Q → Q.within A.outer →
    Small A B j Q → Stored A B (j-1) old → Offered A B j Q old (f A B j Q old)

def Board.pick (A : Board) (L : Finset IDSet) : IDSet :=
  if hv : L.Nonempty then (exists_max_image L A.W hv).choose else ∅

def proposals (A : Board) (B : Trial) (f : Menu) (j : ℕ) (old : Stage)
    (Q : Box) (atChild : Stage) : Finset IDSet :=
  insert (old Q) ((if Small A B j Q then f A B j Q old else ∅) ∪
    (A.splits Q).image fun C => C.biUnion atChild)

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

lemma is_interval {X : Finset ℝ} {I : Span} :
    I ∈ intervals X ↔ Ends X I := by
  constructor
  · intro m
    obtain ⟨x,hx,k⟩ := mem_biUnion.mp m
    obtain ⟨y,hy,g⟩ := mem_biUnion.mp k
    split at g
    · obtain rfl := mem_singleton.mp g
      exact ⟨hx,hy⟩
    · simp at g
  · intro m
    apply mem_biUnion.mpr
    refine ⟨I.lo,m.1,mem_biUnion.mpr ⟨I.hi,m.2,?_⟩⟩
    rw [dite_eq_left I.proper]
    exact mem_singleton_self _

lemma is_box : Q ∈ A.boxes ↔ A.grid Q := by
  constructor
  · intro m
    obtain ⟨x,hx,k⟩ := mem_biUnion.mp m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    exact ⟨is_interval.mp hx,is_interval.mp hy⟩
  · intro m
    exact mem_biUnion.mpr ⟨Q.X,is_interval.mpr m.1,mem_image.mpr
      ⟨Q.Y,is_interval.mpr m.2,rfl⟩⟩

lemma span_eq {I J : Span} (a : I.within J) (b : J.within I) : I = J := by
  have l := le_antisymm a.1 b.1
  have r := le_antisymm b.2 a.2
  cases I
  cases J
  congr
  · exact l.symm
  · exact r.symm

lemma box_eq (a : P.within Q) (b : Q.within P) : P = Q := by
  have x := span_eq a.1 b.1
  have y := span_eq a.2 b.2
  cases P
  cases Q
  congr

lemma child_smaller (g : A.grid Q) (a : P.within Q) (ne : P ≠ Q) :
    A.size P < A.size Q := by
  apply card_lt_card
  constructor
  · intro R hR
    obtain ⟨m,u⟩ := mem_filter.mp hR
    exact mem_filter.mpr ⟨m,btrans u a⟩
  · intro sub
    have m : Q ∈ A.inner Q := mem_filter.mpr ⟨is_box.mpr g,brefl _⟩
    exact ne (box_eq a (mem_filter.mp (sub m)).2)

lemma split_iff : C ∈ A.splits Q ↔ Pieces Q C ∧ C.card ≤ 4 ∧ (∀ P ∈ C, A.grid P) ∧ Q ∉ C := by
  constructor
  · intro m
    obtain ⟨n,hn,k⟩ := mem_biUnion.mp m
    obtain ⟨r,e,d⟩ := mem_filter.mp k
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp r
    rw [mem_range] at hn
    exact ⟨e,by omega,fun _ hp => is_box.mp (sub hp),d⟩
  · rintro ⟨e,w,g,n⟩
    exact mem_biUnion.mpr ⟨C.card,mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun P hp => is_box.mpr (g P hp),rfl⟩,e,n⟩⟩

lemma Board.pick_mem (A : Board) {L : Finset IDSet} (m : L.Nonempty) : A.pick L ∈ L := by
  unfold Board.pick
  rw [dite_eq_left m]
  exact (exists_max_image L A.W m).choose_spec.1

lemma Board.pick_max (A : Board) {L : Finset IDSet} (m : F ∈ L) :
    A.W F ≤ A.W (A.pick L) := by
  have hn : L.Nonempty := ⟨_,m⟩
  rw [Board.pick,dite_eq_left hn]
  exact (exists_max_image L A.W hn).choose_spec.2 F m

/-- One stage of the table. The recursive calls are only on proper subboxes.
Repeated requests for the same entry can share its value. -/
def fill (A : Board) (B : Trial) (f : Menu) (j : ℕ) (old : Stage) (Q : Box) : IDSet :=
  A.pick (proposals A B f j old Q fun P =>
    if _e : A.size P < A.size Q then fill A B f j old P else ∅)
termination_by A.size Q

def matrix (A : Board) (B : Trial) (f : Menu) : ℕ → Stage
  | 0 => fun _ => ∅
  | j+1 => fill A B f (j+1) (matrix A B f j)

def valuation (A : Board) (B : Trial) (f : Menu) : Value :=
  fun j Q => A.W (matrix A B f j Q)

end GridMW
