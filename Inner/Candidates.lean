module

public import Inner.Model
public import Global.Table
public import CoarseGrid.Solution
public import Library.Grid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# A public candidate list for a small box

An ordinary candidate names an input label. A protected candidate names a
grid box whose previously stored packing it represents. The disjoint sum
keeps their names distinct even when their geometric rectangles coincide.
The finite list, local plane and integer profits do not use a comparison.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.Inner

structure Task where
  A : Board
  B : Trial
  j : ℕ
  Q : Box
  old : Stage
  Z : Coarse

namespace Task

structure Valid (t : Task) : Prop where
  h : t.A.Valid
  b : t.B.Valid t.A
  pos : 0 < t.j
  outer : t.Q.within t.A.outer
  small : Small t.A t.B t.j t.Q
  stored : Stored t.A t.B (t.j-1) t.old
  z : t.Z.Valid t.A t.B t.j t.Q

abbrev Entry := ℕ ⊕ Box

local instance : BEq Entry := instBEqOfDecidableEq
local instance : LawfulBEq Entry := instLawfulBEq

def names (t : Task) : List Entry :=
  ((t.A.labels.image Sum.inl) ∪ (t.A.boxes.image Sum.inr)).toList

def label (t : Task) (i : ℕ) := t.names.idxOf (.inl i)
def place (t : Task) (P : Box) := t.names.idxOf (.inr P)
def decode (t : Task) (n : ℕ) := (t.names[n]?).getD (.inl 0)

def rect (t : Task) (n : ℕ) : Box :=
  match t.decode n with
  | .inl i => t.A.rect i
  | .inr P => P

def payload (t : Task) (n : ℕ) : IDSet :=
  match t.decode n with
  | .inl i => {i}
  | .inr P => t.old P

def expand (t : Task) (I : IDSet) := I.biUnion t.payload
def value (t : Task) (n : ℕ) := t.A.W (t.payload n)
def total (t : Task) (I : IDSet) := ∑ n ∈ I, t.value n

abbrev ord (t : Task) := Coarse.ordinary t.A t.B t.j t.Q
abbrev pub (t : Task) := Coarse.publicBox t.A t.Z t.Q

def ordinary (t : Task) : IDSet := (t.A.labels.filter t.ord).image t.label
def prot (t : Task) : IDSet := (t.A.boxes.filter t.pub).image t.place
def all (t : Task) := t.ordinary ∪ t.prot

def span (I : Span) : PackingGrid.Span := ⟨I.lo,I.hi,I.proper⟩

def plane (t : Task) : PackingGrid.Plane :=
  ⟨fun a => if a then t.Z.ay else t.Z.ax,
   fun n a => span (if a then (t.rect n).Y else (t.rect n).X)⟩

def G (t : Task) := (2 * (t.A.scale.g+1))^2
def unit (t : Task) := t.A.scale.α * t.B.lower t.j / t.G
def J (t : Task) := ⌈(t.G : ℝ) * t.A.scale.Γ^(t.A.scale.T+1) / t.A.scale.α⌉₊

def amount (t : Task) (n : ℕ) := ⌊t.value n / t.unit⌋₊

def profit (t : Task) : Layer.Profits
  | false, n => if n ∈ t.prot then 0 else t.amount n
  | true, n => if n ∈ t.prot then t.amount n else 0

def problem (t : Task) : Short.Problem :=
  ⟨t.Q,t.rect,t.prot,t.profit,t.A.scale.k⟩

def localList (t : Task) (f : LocalMethod) :=
  f t.problem t.plane t.all t.A.scale.g t.J t.A.scale.α

def menu (t : Task) (f : LocalMethod) := (t.localList f).image t.expand

variable {t : Task} {i n k : ℕ} {P R : Box}

lemma read_label (m : i ∈ t.A.labels) : t.decode (t.label i) = Sum.inl i := by
  have h : Sum.inl i ∈ t.names :=
    mem_toList.mpr (mem_union_left _ (mem_image_of_mem _ m))
  rw [decode,label,List.getElem?_idxOf h,Option.getD_some]

lemma read_place (g : t.A.grid P) : t.decode (t.place P) = Sum.inr P := by
  have h : Sum.inr P ∈ t.names :=
    mem_toList.mpr (mem_union_right _ (mem_image_of_mem _ (is_box.mpr g)))
  rw [decode,place,List.getElem?_idxOf h,Option.getD_some]

lemma label_rect (m : i ∈ t.A.labels) : t.rect (t.label i) = t.A.rect i := by
  rw [rect,read_label m]

lemma place_rect (g : t.A.grid P) : t.rect (t.place P) = P := by
  rw [rect,read_place g]

lemma label_payload (m : i ∈ t.A.labels) : t.payload (t.label i) = {i} := by
  rw [payload,read_label m]

lemma place_payload (g : t.A.grid P) : t.payload (t.place P) = t.old P := by
  rw [payload,read_place g]

lemma distinct (m : i ∈ t.A.labels) (g : t.A.grid P) : t.label i ≠ t.place P := by
  intro eq
  have := congrArg t.decode eq
  rw [read_label m,read_place g] at this
  contradiction

lemma mem_ord : n ∈ t.ordinary ↔ ∃ i, t.ord i ∧ t.label i = n := by
  constructor
  · intro m
    obtain ⟨i,h,e⟩ := mem_image.mp m
    exact ⟨i,(mem_filter.mp h).2,e⟩
  · rintro ⟨i,h,e⟩
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨h.1,h⟩,e⟩

lemma mem_prot : n ∈ t.prot ↔ ∃ P, t.pub P ∧ t.place P = n := by
  constructor
  · intro m
    obtain ⟨P,h,e⟩ := mem_image.mp m
    exact ⟨P,(mem_filter.mp h).2,e⟩
  · rintro ⟨P,h,e⟩
    exact mem_image.mpr ⟨P,mem_filter.mpr ⟨is_box.mpr h.2.1,h⟩,e⟩

lemma mem_all : n ∈ t.all ↔ (∃ i, t.ord i ∧ t.label i = n) ∨
    (∃ P, t.pub P ∧ t.place P = n) := by
  rw [all,mem_union,mem_ord,mem_prot]

lemma same (t : Task) (n k : ℕ) :
    (t.rect n).meets (t.rect k) ↔ PackingGrid.Meets t.plane n k := by
  constructor
  · rintro ⟨x,y,u,v⟩ (_|_)
    · exact ⟨x,u.1,v.1⟩
    · exact ⟨y,u.2,v.2⟩
  · intro hit
    obtain ⟨x,u,v⟩ := hit false
    obtain ⟨y,w,z⟩ := hit true
    exact ⟨x,y,⟨u,w⟩,v,z⟩

end Task
end GridMW.Inner
