module

public import Bands.Model
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ByContra

@[expose] public section

/-! Elementary geometry used throughout the construction. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {I J K : Span} {P Q R : Box} {B : Problem} {x y : ℝ}

lemma srefl (I : Span) : I.within I := ⟨le_rfl, le_rfl⟩

lemma strans (a : I.within J) (b : J.within K) : I.within K :=
  ⟨b.1.trans a.1, a.2.trans b.2⟩

lemma brefl (P : Box) : P.within P := ⟨srefl _, srefl _⟩

lemma btrans (a : P.within Q) (b : Q.within R) : P.within R :=
  ⟨strans a.1 b.1, strans a.2 b.2⟩

lemma shup (a : I.within J) (h : I.hit x) : J.hit x :=
  ⟨a.1.trans_lt h.1, h.2.trans_le a.2⟩

lemma bhup (a : P.within Q) (h : P.hit x y) : Q.hit x y :=
  ⟨shup a.1 h.1, shup a.2 h.2⟩

lemma meetUp {P' Q' : Box} (a : P.within P') (b : Q.within Q') (h : P.meets Q) :
    P'.meets Q' := by
  obtain ⟨x,y,hx,hy⟩ := h
  exact ⟨x,y,bhup a hx,bhup b hy⟩

lemma meetSelf (P : Box) : P.meets P := by
  obtain ⟨x,x₁,x₂⟩ := exists_between P.X.proper
  obtain ⟨y,y₁,y₂⟩ := exists_between P.Y.proper
  exact ⟨x,y,⟨⟨x₁,x₂⟩,y₁,y₂⟩,⟨x₁,x₂⟩,y₁,y₂⟩

lemma overlap_of_within (h : I.within J) : Overlap I J := by
  obtain ⟨x,a,b⟩ := exists_between I.proper
  exact ⟨x,⟨a,b⟩,shup h ⟨a,b⟩⟩

lemma overlap_of_bounds (a : I.lo < J.hi) (b : J.lo < I.hi) : Overlap I J := by
  have lt : max I.lo J.lo < min I.hi J.hi :=
    max_lt (lt_min I.proper a) (lt_min b J.proper)
  obtain ⟨z,hz,zh⟩ := exists_between lt
  exact ⟨z,⟨(max_lt_iff.mp hz).1,(lt_min_iff.mp zh).1⟩,
    (max_lt_iff.mp hz).2,(lt_min_iff.mp zh).2⟩

lemma before_or_after (n : ¬ Overlap I J) : I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
  by_cases q : I.hi ≤ J.lo
  · exact .inl q
  · exact .inr (le_of_not_gt (fun a => n (overlap_of_bounds a (not_le.mp q))))

lemma meet_of_overlap (a : Overlap P.X Q.X) (b : Overlap P.Y Q.Y) :
    P.meets Q := by
  obtain ⟨x,hx,hx'⟩ := a
  obtain ⟨y,hy,hy'⟩ := b
  exact ⟨x,y,⟨hx,hy⟩,hx',hy'⟩

lemma xOverlap (h : P.meets Q) : Overlap P.X Q.X := by
  obtain ⟨x,y,a,b⟩ := h
  exact ⟨x,a.1,b.1⟩

lemma yOverlap (h : P.meets Q) : Overlap P.Y Q.Y := by
  obtain ⟨x,y,a,b⟩ := h
  exact ⟨y,a.2,b.2⟩

lemma no_hit_side (h : ¬ I.hit x) : I.hi ≤ x ∨ x ≤ I.lo :=
  or_iff_not_imp_right.mpr (fun e => le_of_not_gt (fun f => h ⟨not_le.mp e, f⟩))

lemma Valid.Dpos (v : Valid B) : 1 ≤ B.D := (by decide : 1 ≤ 262144).trans v.large

lemma Valid.Lgt (v : Valid B) : 1 < B.L := by
  have h : (1 : ℝ) < B.D := by exact_mod_cast (show 1 < B.D by have := v.large; omega)
  exact one_lt_pow₀ h (by decide : 4 ≠ 0)

lemma Valid.Lpos (v : Valid B) : 0 < B.L := lt_trans zero_lt_one v.Lgt

/-- In a pure subdivision every intact lighter label of P is exactly an
original lighter label contained in P. -/
def live (B : Problem) (P : Box) := B.light.filter (fun i => (B.rect i).within P)

lemma mem_live {i : ℕ} : i ∈ live B P ↔ i ∈ B.light ∧ (B.rect i).within P := mem_filter

lemma live_mono (a : P.within Q) : live B P ⊆ live B Q := by
  intro i hi
  obtain ⟨l,h⟩ := mem_live.mp hi
  exact mem_live.mpr ⟨l,btrans h a⟩

structure Site (B : Problem) (P : Box) : Prop where
  fit : P.within B.Q
  band : P.Y ∈ B.bands
  walls : Walls B P

lemma Valid.root (h : Valid B) : Site B B.Q :=
  ⟨brefl _,h.tree.start,Or.inl h.walls.1,Or.inl h.walls.2⟩

lemma Site.grid (s : Site B P) (v : Valid B) : OnGrid B.gx B.gy P := by
  refine ⟨⟨?_,?_⟩,v.localY (v.tree.publicEnds _ s.band).1,
    v.localY (v.tree.publicEnds _ s.band).2⟩
  · rcases s.walls.left with a | ⟨i,hi,e,_⟩
    · exact v.localX a
    · rw [← e]
      exact (v.global _ hi).2
  · rcases s.walls.right with a | ⟨i,hi,e,_⟩
    · exact v.localX a
    · rw [← e]
      exact (v.global _ hi).1

lemma Site.rank_le (s : Site B P) (v : Valid B) : B.rank P.Y ≤ B.D :=
  v.tree.levels _ s.band

lemma Site.rank_pos (s : Site B P) (v : Valid B) : 0 < B.rank P.Y :=
  v.tree.rank_pos _ s.band

lemma Site.horizontal (s : Site B P) (h : J ∈ B.bands) (le : J.within P.Y) :
    Site B ⟨P.X,J⟩ := by
  refine ⟨⟨s.fit.1,strans le s.fit.2⟩,h,?_,?_⟩
  · rcases s.walls.left with a | ⟨i,hi,e,b⟩
    · exact .inl a
    · exact .inr ⟨i,hi,e,strans le b⟩
  · rcases s.walls.right with a | ⟨i,hi,e,b⟩
    · exact .inl a
    · exact .inr ⟨i,hi,e,strans le b⟩

def Active (B : Problem) (P : Box) (i : ℕ) :=
  i ∈ B.heavy ∧ (B.rect i).meets P

def ClearY (B : Problem) (P : Box) : Prop :=
  ∀ i, Active B P i → ¬ P.Y.within (B.rect i).Y

def ClearX (B : Problem) (P : Box) : Prop :=
  ∀ i, Active B P i → ¬ P.X.within (B.rect i).X

lemma active_mono (sub : P.within Q) {i : ℕ} (h : Active B P i) : Active B Q i :=
  ⟨h.1,meetUp (brefl _) sub h.2⟩

lemma no_filler (v : Valid B) (labels : (live B P).Nonempty)
    {i : ℕ} (a : Active B P i) (fit : P.within (B.rect i)) : False := by
  obtain ⟨j,hj⟩ := labels
  obtain ⟨l,m⟩ := mem_live.mp hj
  have e := v.pack i (mem_union_left _ a.1) j (mem_union_right _ l)
    (meetUp (btrans m fit) (brefl _) (meetSelf _))
  exact disjoint_left.mp v.distinct a.1 (e.symm ▸ l)

/-- A family of pairwise disjoint subboxes of P. -/
structure Pieces (P : Box) (C : Finset Box) : Prop where
  sub : ∀ Q ∈ C, Q.within P
  apart : ∀ Q ∈ C, ∀ R ∈ C, Q.meets R → Q = R

end Bands
