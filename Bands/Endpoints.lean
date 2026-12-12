module

public import Bands.Core

@[expose] public section

/-!
# Incidences of a fragment with current rectangle endpoints

A corner inside the open box pays for subdivisions of a nonspanning
fragment. We also keep track of endpoints on just one axis. A full-height
peel consumes an x endpoint, and a horizontal subdivision of a full-width
fragment has a surviving y endpoint. Giving the two kinds of endpoints
different coefficients will permit local estimates under every cut.
-/
noncomputable section
open Classical Finset CutCount
namespace Bands

abbrev SideEnd := ℕ × Bool
abbrev Corner := ℕ × Bool × Bool

def ep (I : Span) (a : Bool) : ℝ := if a then I.hi else I.lo

def cx (B : Problem) (z : Corner) := ep (B.rect z.1).X z.2.1
def cy (B : Problem) (z : Corner) := ep (B.rect z.1).Y z.2.2

def xt (B : Problem) (P : Box) : Finset SideEnd :=
  (B.heavy ×ˢ (univ : Finset Bool)).filter fun z =>
    (B.rect z.1).meets P ∧ P.X.hit (ep (B.rect z.1).X z.2)

def yt (B : Problem) (P : Box) : Finset SideEnd :=
  (B.heavy ×ˢ (univ : Finset Bool)).filter fun z =>
    (B.rect z.1).meets P ∧ P.Y.hit (ep (B.rect z.1).Y z.2)

def ct (B : Problem) (P : Box) : Finset Corner :=
  (B.heavy ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)).filter fun z =>
    (B.rect z.1).meets P ∧ P.hit (cx B z) (cy B z)

variable {B : Problem} {P Q : Box} {I J : Span} {C : Finset Box}
  {z : SideEnd} {u : Corner}

lemma mem_xt : z ∈ xt B P ↔ Active B P z.1 ∧ P.X.hit (ep (B.rect z.1).X z.2) := by
  simp [xt,Active,and_assoc]

lemma mem_yt : z ∈ yt B P ↔ Active B P z.1 ∧ P.Y.hit (ep (B.rect z.1).Y z.2) := by
  simp [yt,Active,and_assoc]

lemma mem_ct : u ∈ ct B P ↔ Active B P u.1 ∧ P.hit (cx B u) (cy B u) := by
  simp [ct,Active,and_assoc]

lemma xt_mono (h : Q.within P) : xt B Q ⊆ xt B P := by
  intro z hz
  obtain ⟨a,b⟩ := mem_xt.mp hz
  exact mem_xt.mpr ⟨active_mono h a,shup h.1 b⟩

lemma yt_mono (h : Q.within P) : yt B Q ⊆ yt B P := by
  intro z hz
  obtain ⟨a,b⟩ := mem_yt.mp hz
  exact mem_yt.mpr ⟨active_mono h a,shup h.2 b⟩

lemma ct_mono (h : Q.within P) : ct B Q ⊆ ct B P := by
  intro z hz
  obtain ⟨a,b⟩ := mem_ct.mp hz
  exact mem_ct.mpr ⟨active_mono h a,bhup h b⟩

lemma ep_in (h : Overlap I J) (no : ¬ J.within I) : ∃ d, J.hit (ep I d) := by
  obtain ⟨x,a,b⟩ := h
  by_cases l : J.lo < I.lo
  · exact ⟨false, l, a.1.trans b.2⟩
  · have e : I.hi < J.hi := lt_of_not_ge (fun q => no ⟨le_of_not_gt l,q⟩)
    exact ⟨true, b.1.trans a.2, e⟩

lemma x_exists {i : ℕ} (a : Active B P i) (no : ¬P.X.within (B.rect i).X) :
    ∃ s, (i,s) ∈ xt B P := by
  obtain ⟨s,hs⟩ := ep_in (xOverlap a.2) no
  exact ⟨s,mem_xt.mpr ⟨a,hs⟩⟩

lemma y_exists {i : ℕ} (a : Active B P i) (no : ¬P.Y.within (B.rect i).Y) :
    ∃ s, (i,s) ∈ yt B P := by
  obtain ⟨s,hs⟩ := ep_in (yOverlap a.2) no
  exact ⟨s,mem_yt.mpr ⟨a,hs⟩⟩

lemma corner_exists (a : ClearX B P) (b : ClearY B P)
    {i : ℕ} (m : Active B P i) : (ct B P).Nonempty := by
  obtain ⟨l,hl⟩ := ep_in (xOverlap m.2) (a i m)
  obtain ⟨r,hr⟩ := ep_in (yOverlap m.2) (b i m)
  exact ⟨(i,l,r),mem_ct.mpr ⟨m,hl,hr⟩⟩

lemma xt_le_c (s : ClearY B P) : (xt B P).card ≤ (ct B P).card := by
  refine card_le_card_of_surjOn (fun u : Corner => (u.1,u.2.1)) ?_
  intro z hz
  obtain ⟨a,hx⟩ := mem_xt.mp hz
  obtain ⟨r,hr⟩ := ep_in (yOverlap a.2) (s _ a)
  exact ⟨(z.1,z.2,r),mem_ct.mpr ⟨a,hx,hr⟩,rfl⟩

lemma yt_le_c (s : ClearX B P) : (yt B P).card ≤ (ct B P).card := by
  refine card_le_card_of_surjOn (fun u : Corner => (u.1,u.2.2)) ?_
  intro z hz
  obtain ⟨a,hy⟩ := mem_yt.mp hz
  obtain ⟨l,hl⟩ := ep_in (xOverlap a.2) (s _ a)
  exact ⟨(z.1,l,z.2),mem_ct.mpr ⟨a,hl,hy⟩,rfl⟩

lemma yt_pos_of_corner (s : (ct B P).Nonempty) : 0 < (yt B P).card := by
  obtain ⟨u,hu⟩ := s
  obtain ⟨a,b⟩ := mem_ct.mp hu
  exact card_pos.mpr ⟨(u.1,u.2.2),mem_yt.mpr ⟨a,b.2⟩⟩

lemma xt_bound (B : Problem) (P : Box) : (xt B P).card ≤ 2*B.heavy.card := by
  unfold xt
  apply le_trans (card_filter_le _ _)
  simp [Nat.mul_comm]

lemma yt_bound (B : Problem) (P : Box) : (yt B P).card ≤ 2*B.heavy.card := by
  unfold yt
  apply le_trans (card_filter_le _ _)
  simp [Nat.mul_comm]

lemma ct_bound (B : Problem) (P : Box) : (ct B P).card ≤ 4*B.heavy.card := by
  unfold ct
  apply le_trans (card_filter_le _ _)
  simp [Nat.mul_comm]

lemma cardBudget {α : Type} (A : Finset α) (f : Box → Finset α)
    (sub : ∀ Q ∈ C, f Q ⊆ A)
    (unique : ∀ Q ∈ C, ∀ R ∈ C, ∀ a, a ∈ f Q → a ∈ f R → Q = R) :
    (∑ Q ∈ C, (f Q).card) ≤ A.card := by
  classical
  have hd : (C : Set Box).PairwiseDisjoint f := by
    intro Q hQ R hR ne
    exact disjoint_left.mpr (fun a x y => ne (unique Q hQ R hR a x y))
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr sub)

lemma Pieces.corners (pcs : Pieces P C) (B : Problem) :
    (∑ Q ∈ C, (ct B Q).card) ≤ (ct B P).card := by
  apply cardBudget _ _ (fun Q hQ => ct_mono (pcs.sub Q hQ))
  intro Q hQ R hR a x y
  exact pcs.apart Q hQ R hR ⟨_,_,(mem_ct.mp x).2,(mem_ct.mp y).2⟩

lemma Pieces.xs (pcs : Pieces P C) (B : Problem)
    (same : ∀ Q ∈ C, Q.Y = P.Y) :
    (∑ Q ∈ C, (xt B Q).card) ≤ (xt B P).card := by
  apply cardBudget _ _ (fun Q hQ => xt_mono (pcs.sub Q hQ))
  intro Q hQ R hR a x y
  have he : Q.Y = R.Y := (same Q hQ).trans (same R hR).symm
  exact pcs.apart Q hQ R hR (meet_of_overlap ⟨_,(mem_xt.mp x).2,(mem_xt.mp y).2⟩
    (overlap_of_within (he ▸ srefl _)))

lemma Pieces.ys (pcs : Pieces P C) (B : Problem)
    (same : ∀ Q ∈ C, Q.X = P.X) :
    (∑ Q ∈ C, (yt B Q).card) ≤ (yt B P).card := by
  apply cardBudget _ _ (fun Q hQ => yt_mono (pcs.sub Q hQ))
  intro Q hQ R hR a x y
  have he : Q.X = R.X := (same Q hQ).trans (same R hR).symm
  exact pcs.apart Q hQ R hR (meet_of_overlap (overlap_of_within (he ▸ srefl _))
    ⟨_,(mem_yt.mp x).2,(mem_yt.mp y).2⟩)

end Bands
