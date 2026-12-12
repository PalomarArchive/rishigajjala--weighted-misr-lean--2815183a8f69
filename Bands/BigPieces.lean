module

public import Bands.Fees
public import Global.Bounds

@[expose] public section

/-! Geometry of two vertical cuts followed by one horizontal cut in
the intervening strip. The medians for both axes may use the same family. -/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.Big

variable {Q P R : Box} {a b x y : ℝ} {A : Board} {U : IDSet}

def bottom (Q : Box) (y : ℝ) (hy : Q.Y.hit y) : Span := ⟨Q.Y.lo,y,hy.1⟩
def top (Q : Box) (y : ℝ) (hy : Q.Y.hit y) : Span := ⟨y,Q.Y.hi,hy.2⟩

def kids (Q : Box) (a b y : ℝ) (hy : Q.Y.hit y) :=
  sides Q a b ∪ (sliver (bottom Q y hy) a b ∪ sliver (top Q y hy) a b)

lemma four (Q : Box) (a b y : ℝ) (hy : Q.Y.hit y) : (kids Q a b y hy).card ≤ 4 :=
  (card_union_le _ _).trans (Nat.add_le_add (sides_card _ _ _)
    ((card_union_le _ _).trans (Nat.add_le_add (sliver_card _ _ _) (sliver_card _ _ _))))

lemma mem_kids {hy : Q.Y.hit y} :
    P ∈ kids Q a b y hy ↔
      ((P.X.lo = Q.X.lo ∧ P.X.hi = a ∧ P.Y = Q.Y) ∨
       (P.X.lo = b ∧ P.X.hi = Q.X.hi ∧ P.Y = Q.Y)) ∨
      ((P.X.lo = a ∧ P.X.hi = b ∧ P.Y = bottom Q y hy) ∨
       (P.X.lo = a ∧ P.X.hi = b ∧ P.Y = top Q y hy)) := by
  rw [kids,mem_union,mem_sides,mem_union,mem_sliver,mem_sliver]

lemma within_kids (m : Between Q a b) {hy : Q.Y.hit y}
    (hp : P ∈ kids Q a b y hy) : P.within Q := by
  rcases mem_union.mp hp with side|mid
  · exact m.side_pieces.sub _ side
  rcases mem_union.mp mid with low|high
  · obtain ⟨l,r,v⟩ := mem_sliver.mp low
    exact ⟨⟨m.lo.trans l.ge,r.le.trans m.hi⟩,v.symm ▸
      (show (bottom Q y hy).within Q.Y from ⟨le_rfl,hy.2.le⟩)⟩
  · obtain ⟨l,r,v⟩ := mem_sliver.mp high
    exact ⟨⟨m.lo.trans l.ge,r.le.trans m.hi⟩,v.symm ▸
      (show (top Q y hy).within Q.Y from ⟨hy.1.le,le_rfl⟩)⟩

lemma disjoint_kids (m : Between Q a b) (hy : Q.Y.hit y) :
    Pieces Q (kids Q a b y hy) := by
  refine ⟨fun _ h => within_kids m h,?_⟩
  intro P hp R hr meet
  obtain ⟨u,v,⟨⟨lo,hi⟩,pv⟩,⟨lo',hi'⟩,rv⟩ := meet
  have ab := m.mid
  rcases mem_kids.mp hp with (⟨l,h,e⟩|⟨l,h,e⟩)|(⟨l,h,e⟩|⟨l,h,e⟩) <;>
    rcases mem_kids.mp hr with (⟨l',h',e'⟩|⟨l',h',e'⟩)|(⟨l',h',e'⟩|⟨l',h',e'⟩)
  all_goals first
    | exact box_ext (l.trans l'.symm) (h.trans h'.symm) (e.trans e'.symm)
    | linarith only [lo,hi,lo',hi',ab,l,h,l',h']
    | rw [e] at pv
      rw [e'] at rv
      simp only [Span.hit,bottom,top] at pv rv
      first | exact (lt_asymm pv.2 rv.1).elim
            | exact (lt_asymm rv.2 pv.1).elim

lemma on_grid {hy : Q.Y.hit y} (grid : A.grid Q)
    (ha : a ∈ A.gridX) (hb : b ∈ A.gridX) (gy : y ∈ A.gridY)
    (hp : P ∈ kids Q a b y hy) : A.grid P := by
  rcases mem_kids.mp hp with (⟨l,h,e⟩|⟨l,h,e⟩)|(⟨l,h,e⟩|⟨l,h,e⟩) <;>
    unfold Board.grid OnGrid Ends <;> rw [l,h,e]
  · exact ⟨⟨grid.1.1,ha⟩,grid.2⟩
  · exact ⟨⟨hb,grid.1.2⟩,grid.2⟩
  · exact ⟨⟨ha,hb⟩,grid.2.1,gy⟩
  · exact ⟨⟨ha,hb⟩,gy,grid.2.2⟩

lemma halves {hy : Q.Y.hit y} {f g : ℕ → ℝ}
    (mx : Median U f x) (my : Median U g y)
    (stabs : ∀ i ∈ U, (A.rect i).hit (f i) (g i))
    (h : Bracket A.gridX Q A.rect A.w U A.scale.L x a b)
    (hp : P ∈ kids Q a b y hy) :
    2 * (A.slice U P).card ≤ U.card := by
  have inner (i) (hi : i ∈ A.slice U P) : P.hit (f i) (g i) :=
    bhup (mem_filter.mp hi).2 (stabs i (mem_filter.mp hi).1)
  rcases mem_kids.mp hp with (⟨_,r,_⟩|⟨l,_,_⟩)|(⟨_,_,e⟩|⟨_,_,e⟩)
  · exact mx.left_card (filter_subset _ _) fun i hi =>
      (inner i hi).1.2.trans_le (r.le.trans h.le)
  · exact mx.right_card (filter_subset _ _) fun i hi =>
      (h.ge.trans l.ge).trans_lt (inner i hi).1.1
  · apply my.left_card (filter_subset _ _)
    intro i hi
    have m := (inner i hi).2
    rw [e] at m
    exact m.2
  · apply my.right_card (filter_subset _ _)
    intro i hi
    have m := (inner i hi).2
    rw [e] at m
    exact m.1

lemma route {hy : Q.Y.hit y} (fit : R.within Q)
    (na : ¬ R.X.hit a) (nb : ¬ R.X.hit b) :
    (∃ P ∈ kids Q a b y hy, R.within P) ∨
    ∃ M ∈ sliver Q.Y a b, R.within M ∧ R.Y.hit y := by
  obtain ⟨M,hm,sub⟩ := strips_cover fit na nb
  rcases mem_union.mp hm with out|mid
  · exact .inl ⟨M,mem_union_left _ out,sub⟩
  by_cases cut : R.Y.hit y
  · exact .inr ⟨M,mid,sub,cut⟩
  obtain ⟨l,r,_⟩ := mem_sliver.mp mid
  rcases no_hit_side cut with left|right
  · exact .inl ⟨⟨M.X,bottom Q y hy⟩,
      mem_kids.mpr (.inr (.inl ⟨l,r,rfl⟩)),sub.1,fit.2.1,left⟩
  · exact .inl ⟨⟨M.X,top Q y hy⟩,
      mem_kids.mpr (.inr (.inr ⟨l,r,rfl⟩)),sub.1,right,fit.2.2⟩

end GridMW.Big
