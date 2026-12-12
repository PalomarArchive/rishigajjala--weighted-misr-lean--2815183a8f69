module

public import Bands.Horizontal

@[expose] public section

/-! The at most three vertical children between two chosen probes.
Only proper intervals are created, so coincident walls pose no problem. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {P Q R : Box} {a b l r : ℝ} {Y : Span}

lemma box_ext (lo : P.X.lo = Q.X.lo) (hi : P.X.hi = Q.X.hi)
    (same : P.Y = Q.Y) : P = Q := by
  rcases P with ⟨⟨_,_,_⟩,_⟩
  rcases Q with ⟨⟨_,_,_⟩,_⟩
  dsimp at lo hi same
  subst_vars
  rfl

def sliver (Y : Span) (l r : ℝ) : Finset Box :=
  if h : l < r then {⟨⟨l,r,h⟩,Y⟩} else ∅

lemma sliver_card (Y : Span) (l r : ℝ) : (sliver Y l r).card ≤ 1 := by
  unfold sliver
  split <;> simp

lemma mem_sliver : Q ∈ sliver Y l r ↔ Q.X.lo = l ∧ Q.X.hi = r ∧ Q.Y = Y := by
  constructor
  · intro h
    unfold sliver at h
    split at h
    · obtain rfl := mem_singleton.mp h
      exact ⟨rfl,rfl,rfl⟩
    · exact (notMem_empty _ h).elim
  · rintro ⟨a,b,c⟩
    have h : l < r := by rw [← a,← b]; exact Q.X.proper
    rw [sliver,dite_eq_left h]
    exact mem_singleton.mpr (box_ext a b c)

def sides (P : Box) (a b : ℝ) :=
  sliver P.Y P.X.lo a ∪ sliver P.Y b P.X.hi

def strips (P : Box) (a b : ℝ) := sides P a b ∪ sliver P.Y a b

lemma sides_card (P : Box) (a b : ℝ) : (sides P a b).card ≤ 2 :=
  (card_union_le _ _).trans (Nat.add_le_add (sliver_card _ _ _) (sliver_card _ _ _))

lemma strips_card (P : Box) (a b : ℝ) : (strips P a b).card ≤ 3 :=
  (card_union_le _ _).trans (Nat.add_le_add (sides_card _ _ _) (sliver_card _ _ _))

lemma mem_sides : Q ∈ sides P a b ↔
    (Q.X.lo = P.X.lo ∧ Q.X.hi = a ∧ Q.Y = P.Y) ∨
    (Q.X.lo = b ∧ Q.X.hi = P.X.hi ∧ Q.Y = P.Y) := by
  rw [sides,mem_union,mem_sliver,mem_sliver]

lemma mem_strips : Q ∈ strips P a b ↔
    ((Q.X.lo = P.X.lo ∧ Q.X.hi = a ∧ Q.Y = P.Y) ∨
    (Q.X.lo = b ∧ Q.X.hi = P.X.hi ∧ Q.Y = P.Y)) ∨
    (Q.X.lo = a ∧ Q.X.hi = b ∧ Q.Y = P.Y) := by
  rw [strips,mem_union,mem_sides,mem_sliver]

lemma sides_same (h : Q ∈ sides P a b) : Q.Y = P.Y :=
  (mem_sides.mp h).elim (fun l => l.2.2) (fun r => r.2.2)

lemma strips_same (h : Q ∈ strips P a b) : Q.Y = P.Y :=
  (mem_union.mp h).elim sides_same (fun m => (mem_sliver.mp m).2.2)

structure Between (P : Box) (a b : ℝ) : Prop where
  lo : P.X.lo ≤ a
  mid : a ≤ b
  hi : b ≤ P.X.hi

lemma Between.pieces (h : Between P a b) : Pieces P (strips P a b) := by
  constructor
  · intro Q hQ
    refine ⟨?_,(strips_same hQ) ▸ srefl _⟩
    rcases mem_strips.mp hQ with (⟨l,r,_⟩|⟨l,r,_⟩)|⟨l,r,_⟩
    · exact ⟨l.ge, r.le.trans (h.mid.trans h.hi)⟩
    · exact ⟨(h.lo.trans h.mid).trans l.ge, r.le⟩
    · exact ⟨h.lo.trans l.ge, r.le.trans h.hi⟩
  · intro Q hQ R hR hu
    obtain ⟨x,⟨qx,xq⟩,rx,xr⟩ := xOverlap hu
    have ab := h.mid
    rcases mem_strips.mp hQ with (⟨l,r,yl⟩|⟨l,r,yl⟩)|⟨l,r,yl⟩ <;>
      rcases mem_strips.mp hR with (⟨m,n,ym⟩|⟨m,n,ym⟩)|⟨m,n,ym⟩
    · exact box_ext (l.trans m.symm) (r.trans n.symm) (yl.trans ym.symm)
    · linarith
    · linarith
    · linarith
    · exact box_ext (l.trans m.symm) (r.trans n.symm) (yl.trans ym.symm)
    · linarith
    · linarith
    · linarith
    · exact box_ext (l.trans m.symm) (r.trans n.symm) (yl.trans ym.symm)

lemma Between.side_pieces (h : Between P a b) : Pieces P (sides P a b) where
  sub := fun Q m => h.pieces.sub Q (mem_union_left _ m)
  apart := fun Q m R u => h.pieces.apart Q (mem_union_left _ m) R (mem_union_left _ u)

/-- A surviving label on one side is contained in a proper outer strip,
including when an outer strip on the other side is absent. -/
lemma side_cover (h : R.within P) (pos : R.X.hi ≤ a ∨ b ≤ R.X.lo) :
    ∃ Q ∈ sides P a b, R.within Q := by
  rcases pos with l | r
  · have p := (h.1.1.trans_lt R.X.proper).trans_le l
    exact ⟨⟨⟨P.X.lo,a,p⟩,P.Y⟩,mem_sides.mpr (.inl ⟨rfl,rfl,rfl⟩),⟨h.1.1,l⟩,h.2⟩
  · have p := (r.trans_lt R.X.proper).trans_le h.1.2
    exact ⟨⟨⟨b,P.X.hi,p⟩,P.Y⟩,mem_sides.mpr (.inr ⟨rfl,rfl,rfl⟩),⟨r,h.1.2⟩,h.2⟩

lemma strips_cover (h : R.within P) (na : ¬ R.X.hit a) (nb : ¬ R.X.hit b) :
    ∃ Q ∈ strips P a b, R.within Q := by
  by_cases outside : R.X.hi ≤ a ∨ b ≤ R.X.lo
  · obtain ⟨Q,m,f⟩ := side_cover h outside
    exact ⟨Q,mem_union_left _ m,f⟩
  · have e := not_or.mp outside
    have l := (no_hit_side na).resolve_left e.1
    have r := (no_hit_side nb).resolve_right e.2
    have p := (l.trans_lt R.X.proper).trans_le r
    exact ⟨⟨⟨a,b,p⟩,P.Y⟩,mem_strips.mpr (.inr ⟨rfl,rfl,rfl⟩),⟨l,r⟩,h.2⟩

end Bands
