module

public import Double.Count
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Open-interval geometry and windows certified by a single interval. -/
noncomputable section
open Classical Finset
namespace CutCount

variable {I J : Span} {P Q : Box} {x y L : ℝ} {S : Scene} {p : HSupport}

def Span.mid (I : Span) : ℝ := (I.lo + I.hi) / 2
def Span.closed (I : Span) (x : ℝ) := I.lo ≤ x ∧ x ≤ I.hi
def Span.hasEnd (I J : Span) := I.hit J.lo ∨ I.hit J.hi

lemma Span.mid_hit (I : Span) : I.hit I.mid := by
  unfold hit mid
  constructor <;> linarith [I.proper]

lemma Span.pass (h : I.within J) (g : I.hit x) : J.hit x :=
  ⟨h.1.trans_lt g.1, g.2.trans_le h.2⟩

lemma Box.pass (h : P.within Q) (g : P.hit x y) : Q.hit x y :=
  ⟨Span.pass h.1 g.1, Span.pass h.2 g.2⟩

lemma Span.nested (h : I.hit x) (g : J.hit x) (e : ¬ I.hasEnd J) : I.within J := by
  constructor
  · by_contra! hf
    exact e (.inl ⟨hf, g.1.trans h.2⟩)
  · by_contra! hf
    exact e (.inr ⟨h.1.trans g.2, hf⟩)

lemma Span.claimGap (h : I.hit x) (g : J.closed x) (e : ¬ I.hasEnd J) :
    I.within J := by
  constructor
  · by_contra! hf
    exact e (.inl ⟨hf, g.1.trans_lt h.2⟩)
  · by_contra! hf
    exact e (.inr ⟨h.1.trans_le g.2, hf⟩)

def Span.spans (I J : Span) : Prop := I.lo < J.lo ∧ J.hi < I.hi

lemma Span.spanned (h : I.spans J) : J.within I := ⟨h.1.le,h.2.le⟩

structure Runs where
  pivots : Finset ℝ
  witnesses : Finset ℕ
  gaps : Finset Span

structure Certificate (S : Scene) (p : HSupport) (I : Span) (C : Runs) : Prop where
  starts : ∀ z ∈ C.pivots, z ∈ p.anchor ∧ I.hit z
  single : ∀ i ∈ p.members, ∀ z ∈ C.pivots, ∀ w ∈ C.pivots,
    (S.rect i).X.hit z → (S.rect i).X.hit w → z = w
  members : C.witnesses ⊆ p.members
  count : C.witnesses.card ≤ C.pivots.card
  gaps_count : C.gaps.card ≤ C.pivots.card + 1
  clear : ∀ g ∈ C.gaps, g.within I ∧ ∀ z ∈ p.anchor, ¬g.hit z
  first : ∃ g ∈ C.gaps, g.lo = I.lo
  cover : ∀ x, I.hit x → (∀ g ∈ C.gaps, ¬ g.closed x) →
    ∃ k ∈ C.witnesses, (S.rect k).X.hit x ∧
      ∀ J : Span, J.hit x → (∀ g ∈ C.gaps, ¬ J.hasEnd g) → (S.rect k).X.spans J

lemma empty_runs (vac : ∀ z ∈ p.anchor, ¬I.hit z) :
    ∃ C, Certificate S p I C := by
  refine ⟨⟨∅,∅,{I}⟩, ?_⟩
  constructor
  · simp
  · simp
  · exact empty_subset _
  · exact le_rfl
  · simp
  · intro g hg
    obtain rfl := mem_singleton.mp hg
    exact ⟨⟨le_rfl,le_rfl⟩,vac⟩
  · exact ⟨_,mem_singleton_self _,rfl⟩
  · intro z hz no
    exact (no _ (mem_singleton_self _) ⟨hz.1.le,hz.2.le⟩).elim

lemma extend_runs {C : Runs} {k : ℕ} {z w : ℝ}
    (az : z ∈ p.anchor) (iz : I.hit z) (zw : z ≤ w) (wi : w < I.hi)
    (start : ∀ y ∈ p.anchor, I.hit y → z ≤ y)
    (mk : k ∈ p.members) (hz : (S.rect k).X.hit z) (hw : (S.rect k).X.hit w)
    (apart : ∀ i ∈ p.members, (S.rect i).X.hit z →
      ∀ y ∈ p.anchor, I.hit y → (S.rect i).X.hit y → y ≤ w)
    (rest : Certificate S p ⟨w,I.hi,wi⟩ C) : ∃ W, Certificate S p I W := by
  let G : Span := ⟨I.lo,z,iz.1⟩
  let J : Span := ⟨w,I.hi,wi⟩
  have sub : J.within I := ⟨(iz.1.trans_le zw).le,le_rfl⟩
  have after (y) (hy : y ∈ C.pivots) : w < y := (rest.starts y hy).2.1
  have fresh : z ∉ C.pivots := fun h => not_lt.mpr zw (after z h)
  refine ⟨⟨insert z C.pivots,insert k C.witnesses,insert G C.gaps⟩, ?_⟩
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl | m
    · exact ⟨az,iz⟩
    · exact ⟨(rest.starts _ m).1,Span.pass sub (rest.starts _ m).2⟩
  · intro i mi y my v mv hy hv
    have no (qi : (S.rect i).X.hit z) (u) (mu : u ∈ C.pivots) (hu : (S.rect i).X.hit u) :
        False := not_lt.mpr (apart i mi qi u (rest.starts u mu).1
          (Span.pass sub (rest.starts _ mu).2) hu) (after u mu)
    rcases mem_insert.mp my with rfl|ly <;> rcases mem_insert.mp mv with rfl|lv
    · rfl
    · exact (no hy _ lv hv).elim
    · exact (no hv _ ly hy).elim
    · exact rest.single _ mi _ ly _ lv hy hv
  · exact insert_subset mk rest.members
  · change (insert k C.witnesses).card ≤ (insert z C.pivots).card
    rw [card_insert_of_notMem fresh]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ rest.count)
  · change (insert G C.gaps).card ≤ (insert z C.pivots).card + 1
    rw [card_insert_of_notMem fresh]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ rest.gaps_count)
  · intro g hg
    rcases mem_insert.mp hg with rfl|m
    · refine ⟨⟨le_rfl,iz.2.le⟩,?_⟩
      intro y ay gy
      exact not_lt.mpr (start y ay ⟨gy.1,gy.2.trans iz.2⟩) gy.2
    · obtain ⟨a,b⟩ := rest.clear g m
      exact ⟨⟨sub.1.trans a.1,a.2.trans sub.2⟩,b⟩
  · exact ⟨G,mem_insert_self _ _,rfl⟩
  intro x xi clean
  have zx : z < x := lt_of_not_ge (fun e => clean G (mem_insert_self _ _) ⟨xi.1.le,e⟩)
  obtain ⟨g,mg,lo⟩ := rest.first
  change g.lo = w at lo
  rcases lt_trichotomy x w with xw|eq|wx
  · refine ⟨k,mem_insert_self _ _,⟨hz.1.trans zx,xw.trans hw.2⟩,?_⟩
    intro V vx no
    have first : z ≤ V.lo := le_of_not_gt fun v =>
      no G (mem_insert_self _ _) (.inr ⟨v,zx.trans vx.2⟩)
    have last : V.hi ≤ w := le_of_not_gt fun v =>
      no g (mem_insert_of_mem mg) (.inl (lo.symm ▸ (show V.hit w from ⟨vx.1.trans xw,v⟩)))
    exact ⟨hz.1.trans_le first,last.trans_lt hw.2⟩
  · have eq' : g.lo = x := lo.trans eq.symm
    exact (clean g (mem_insert_of_mem mg) ⟨eq'.le,eq'.symm.trans_lt g.proper |>.le⟩).elim
  · obtain ⟨j,mj,hj,reach⟩ := rest.cover x ⟨wx,xi.2⟩
      (fun _ m => clean _ (mem_insert_of_mem m))
    exact ⟨j,mem_insert_of_mem mj,hj,fun V vx no =>
      reach V vx (fun _ m => no _ (mem_insert_of_mem m))⟩

end CutCount
