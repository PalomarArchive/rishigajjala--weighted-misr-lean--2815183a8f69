module

public import Bands.Vertical

@[expose] public section

/-! Removing one full-height fragment by cuts at its two true sides.
There is no need to sort the full-height fragments. The x-endpoint
potential strictly decreases at each such operation. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {B : Problem} {P Q R : Box} {k i : ℕ} {C : Finset Box} {t n : ℕ}

abbrev flank (B : Problem) (P : Box) (k : ℕ) :=
  sides P (B.rect k).X.lo (B.rect k).X.hi

structure Pillar (B : Problem) (P : Box) (k : ℕ) : Prop where
  active : Active B P k
  full : P.Y.within (B.rect k).Y

lemma Pillar.pieces (p : Pillar B P k) : Pieces P (flank B P k) := by
  obtain ⟨x,hx,hx'⟩ := xOverlap p.active.2
  constructor
  · intro Q hQ
    refine ⟨?_,(sides_same hQ) ▸ srefl _⟩
    rcases mem_sides.mp hQ with ⟨l,r,_⟩|⟨l,r,_⟩
    · exact ⟨l.ge,r.le.trans (hx.1.trans hx'.2).le⟩
    · exact ⟨(hx'.1.trans hx.2).le.trans l.ge,r.le⟩
  · intro Q hQ R hR meet
    obtain ⟨z,⟨qz,zq⟩,rz,zr⟩ := xOverlap meet
    have proper := (B.rect k).X.proper
    rcases mem_sides.mp hQ with ⟨l,r,e⟩|⟨l,r,e⟩ <;>
      rcases mem_sides.mp hR with ⟨l',r',e'⟩|⟨l',r',e'⟩
    · exact box_ext (l.trans l'.symm) (r.trans r'.symm) (e.trans e'.symm)
    · linarith
    · linarith
    · exact box_ext (l.trans l'.symm) (r.trans r'.symm) (e.trans e'.symm)

lemma Pillar.site (p : Pillar B P k) (s : Site B P) (h : Q ∈ flank B P k) : Site B Q := by
  refine ⟨btrans (p.pieces.sub Q h) s.fit,(sides_same h).symm ▸ s.band,?_⟩
  rcases mem_sides.mp h with ⟨l,r,e⟩|⟨l,r,e⟩
  · constructor
    · rw [l,e]
      exact s.walls.left
    · exact .inr ⟨k,p.active.1,r.symm,e.symm ▸ p.full⟩
  · constructor
    · exact .inr ⟨k,p.active.1,l.symm,e.symm ▸ p.full⟩
    · rw [r,e]
      exact s.walls.right

lemma not_pillar (a : Active B Q i) (m : Q ∈ flank B P k) : i ≠ k := by
  rintro rfl
  obtain ⟨x,⟨l,r⟩,l',r'⟩ := xOverlap a.2
  rcases mem_sides.mp m with ⟨_,e,_⟩ | ⟨e,_,_⟩ <;> linarith

lemma Pillar.apart (p : Pillar B P k) (v : Valid B) (m : i ∈ B.heavy ∪ B.light)
    (ne : i ≠ k) (touch : (B.rect i).meets P) :
    (B.rect i).X.hi ≤ (B.rect k).X.lo ∨ (B.rect k).X.hi ≤ (B.rect i).X.lo := by
  apply before_or_after
  intro u
  obtain ⟨y,h,g⟩ := yOverlap touch
  exact ne (v.pack i m k (mem_union_left _ p.active.1)
    (meet_of_overlap u ⟨y,h,shup p.full g⟩))

lemma Pillar.cover (p : Pillar B P k) (v : Valid B) (hi : i ∈ live B P) :
    delegated B (flank B P k) i := by
  obtain ⟨l,fit⟩ := mem_live.mp hi
  have ne : i ≠ k := by
    rintro rfl
    exact disjoint_left.mp v.distinct p.active.1 l
  have touch := meetUp (brefl _) fit (meetSelf _)
  obtain ⟨Q,m,f⟩ := side_cover fit (p.apart v (mem_union_right _ l) ne touch)
  exact ⟨Q,m,mem_live.mpr ⟨l,f⟩⟩

lemma Pillar.unique (p : Pillar B P k) (v : Valid B)
    (u : Q ∈ flank B P k) (w : R ∈ flank B P k)
    (a : Active B Q i) (b : Active B R i) : Q = R := by
  have proper := (B.rect k).X.proper
  have sep := p.apart v (mem_union_left _ a.1) (not_pillar a u)
    (active_mono (p.pieces.sub Q u) a).2
  obtain ⟨x,⟨ix,xi⟩,qx,xq⟩ := xOverlap a.2
  obtain ⟨y,⟨iy,yi⟩,ry,yr⟩ := xOverlap b.2
  rcases mem_sides.mp u with ⟨l,r,e⟩|⟨l,r,e⟩ <;>
    rcases mem_sides.mp w with ⟨l',r',e'⟩|⟨l',r',e'⟩
  · exact box_ext (l.trans l'.symm) (r.trans r'.symm) (e.trans e'.symm)
  · rcases sep with h|h <;> linarith
  · rcases sep with h|h <;> linarith
  · exact box_ext (l.trans l'.symm) (r.trans r'.symm) (e.trans e'.symm)

lemma Pillar.ys (p : Pillar B P k) (v : Valid B) :
    (∑ Q ∈ flank B P k, (yt B Q).card) ≤ (yt B P).card := by
  apply cardBudget _ _ (fun Q h => yt_mono (p.pieces.sub _ h))
  intro Q hQ R hR z a b
  exact p.unique v hQ hR (mem_yt.mp a).1 (mem_yt.mp b).1

lemma Pillar.xs (p : Pillar B P k) (v : Valid B) (lab : (live B P).Nonempty) :
    (∑ Q ∈ flank B P k, (xt B Q).card) < (xt B P).card := by
  have no : ¬ P.X.within (B.rect k).X :=
    fun yes => no_filler v lab p.active ⟨yes,p.full⟩
  obtain ⟨s,hs⟩ := x_exists p.active no
  have hd : ((flank B P k) : Set Box).PairwiseDisjoint (xt B) := by
    intro Q hQ R hR ne
    apply disjoint_left.mpr
    intro z a b
    exact ne (p.unique v hQ hR (mem_xt.mp a).1 (mem_xt.mp b).1)
  rw [← card_biUnion hd]
  apply card_lt_card
  refine ⟨biUnion_subset.mpr (fun Q hQ => xt_mono (p.pieces.sub Q hQ)),?_⟩
  intro rev
  obtain ⟨Q,hQ,m⟩ := mem_biUnion.mp (rev hs)
  exact (not_pillar (mem_xt.mp m).1 hQ) rfl

lemma peel (v : Valid B) (ih : Smaller B n) (le : fuel B t P ≤ n)
    (s : Site B P) (room : Room B P t) (lab : (live B P).Nonempty)
    (p : Pillar B P k) : Built B P t := by
  have dec := p.xs v lab
  have plans (Q) (hq : Q ∈ flank B P k) :
      Makes B Q t (B.rank P.Y) (charge B t Q) := by
    have eq := sides_same hq
    have xle : (xt B Q).card ≤ ∑ U ∈ flank B P k, (xt B U).card :=
      single_le_sum (f := fun U => (xt B U).card) (fun U _ => Nat.zero_le _) hq
    have lt : fuel B t Q < fuel B t P := by
      unfold fuel
      rw [eq]
      omega
    have child := ih Q t (lt.trans_le le) (p.site s hq)
      (room.sub (p.pieces.sub Q hq) eq)
    exact child.weaken le_rfl (le_of_eq (congrArg B.rank eq)) le_rfl
  have out := combine p.pieces (charge B t) plans
  have cost := charge_peel p.pieces (fun _ h => sides_same h) (sides_card _ _ _)
    dec (p.ys v) t
  exact (out.pre (goal' := fun i => i ∈ live B P) (fun i hi => p.cover v hi)).weaken
    le_rfl le_rfl cost

end Bands
