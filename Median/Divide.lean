module

public import Median.Line

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace LineCover

open MWISR

variable {s t u : Family} {R : Rectangles} {w : Values}
  {i j n k : ℕ} {p : Point} {P Q : Point → Prop}

/-! At a median of the left endpoints, charge the rectangles meeting
the median to a packing of those rectangles. The two recursive
packings can be united, since all their horizontal projections are
separated by the chosen median. -/

def medianX (s : Family) (R : Rectangles) :=
  if ne : s.Nonempty then (median s (fun i => (R i).X.lo) ne).choose else 0

def west (s : Family) (R : Rectangles) (x : ℝ) :=
  s.filter fun i => (R i).X.hi < x
def east (s : Family) (R : Rectangles) (x : ℝ) :=
  s.filter fun i => x < (R i).X.lo
def mid (s : Family) (R : Rectangles) (x : ℝ) :=
  s.filter fun i => (R i).X.Hit x

lemma picked (R : Rectangles) (ne : s.Nonempty) :
    Median s (fun i => (R i).X.lo) (medianX s R) := by
  rw [medianX, dite_eq_left ne]
  exact (median s _ ne).choose_spec

lemma halves (R : Rectangles) (ne : s.Nonempty) (e : s.card < 2^(k+1)) :
    (west s R (medianX s R)).card < 2^k ∧
    (east s R (medianX s R)).card < 2^k := by
  have a := picked R ne
  have b := a.left_card (t := west s R (medianX s R)) (filter_subset _ _)
    (fun i m => (R i).X.good.trans_lt (mem_filter.mp m).2)
  have c := a.right_card (t := east s R (medianX s R)) (filter_subset _ _)
    (fun _ m => (mem_filter.mp m).2)
  rw [pow_succ] at e
  omega

lemma thirds (s : Family) (R : Rectangles) (x : ℝ) :
    mid s R x ∪ (west s R x ∪ east s R x) = s := by
  ext i
  simp only [mid,west,east,mem_union,mem_filter]
  refine ⟨fun g => g.elim And.left (fun d => d.elim And.left And.left),?_⟩
  intro m
  by_cases a : (R i).X.hi < x
  · exact .inr (.inl ⟨m,a⟩)
  by_cases b : x < (R i).X.lo
  · exact .inr (.inr ⟨m,b⟩)
  exact .inl ⟨m,le_of_not_gt b,le_of_not_gt a⟩

lemma sizes (s : Family) (R : Rectangles) (x : ℝ) :
    (mid s R x).card + ((west s R x).card + (east s R x).card) = s.card := by
  have p : Disjoint (west s R x) (east s R x) := by
    apply disjoint_left.mpr
    intro i l r
    exact ((mem_filter.mp l).2.trans (mem_filter.mp r).2).not_ge (R i).X.good
  have g : Disjoint (mid s R x) (west s R x ∪ east s R x) := by
    apply disjoint_left.mpr
    intro i m t
    rcases mem_union.mp t with h|h
    · exact (mem_filter.mp h).2.not_ge (mem_filter.mp m).2.2
    · exact (mem_filter.mp h).2.not_ge (mem_filter.mp m).2.1
  rw [← card_union_of_disjoint p,← card_union_of_disjoint g,thirds]

lemma far {x : ℝ} :
    ∀ i ∈ west s R x, ∀ j ∈ east s R x, ¬(R i).Meets (R j) := by
  rintro i l j r ⟨_,a,b⟩
  exact ((mem_filter.mp l).2.trans (mem_filter.mp r).2).not_ge (b.1.1.trans a.1.2)

def divide (R : Rectangles) (w : Values) : ℕ → Family → Entries
  | 0,_ => []
  | k+1,s =>
    if s.Nonempty then
      let x := medianX s R
      let t := mid s R x
      line R w x t.card t ++ (divide R w k (west s R x) ++ divide R w k (east s R x))
    else []

/-- Each node adds to the certificate one entry per rectangle first
processed at that node. A zero price is allowed. -/
structure Spec (s : Family) (R : Rectangles) (w : Values) (k : ℕ) (l : Entries) : Prop where
  count : l.length = s.card
  valid : Valid s R l
  cover : Covers s R w l
  cost : ∃ I ∈ packings s R, total l ≤ (k:ℝ) * ∑ i ∈ I, w i

lemma Spec.empty (R : Rectangles) (w : Values) (k : ℕ) :
    Spec ∅ R w k [] := by
  refine ⟨rfl,by simp [Valid],by simp [Covers],∅,nil_legal _ _,?_⟩
  simp [total,amount]

lemma Spec.step {a b c : Entries} {x : ℝ}
    (m : Median s (fun i => (R i).X.lo) x)
    (l : LineSpec (mid s R x) R w x a)
    (p : Spec (west s R x) R w k b) (r : Spec (east s R x) R w k c) :
    Spec s R w (k+1) (a ++ (b ++ c)) := by
  have u := l.valid (show mid s R x ⊆ s from filter_subset _ _) m.chosen
  have left : west s R x ⊆ s := filter_subset _ _
  have right : east s R x ⊆ s := filter_subset _ _
  refine ⟨?_,u.append ((p.valid.mono left).append (r.valid.mono right)),?_,?_⟩
  · rw [List.length_append,List.length_append,l.count,p.count,r.count,sizes]
  · intro i h
    rw [amount_append,amount_append]
    have h' : i ∈ mid s R x ∪ (west s R x ∪ east s R x) := by rwa [thirds]
    have c1 := u.nn (R i).Hit
    have c2 := p.valid.nn (R i).Hit
    have c3 := r.valid.nn (R i).Hit
    rcases mem_union.mp h' with hm|hr
    · exact (l.cover _ hm).trans (le_add_of_nonneg_right (add_nonneg c2 c3))
    · apply le_trans _ (le_add_of_nonneg_left c1)
      rcases mem_union.mp hr with hp|hq
      · exact (p.cover _ hp).trans (le_add_of_nonneg_right c3)
      · exact (r.cover _ hq).trans (le_add_of_nonneg_left c2)
  · obtain ⟨I,mI,xI⟩ := l.cheap
    obtain ⟨J,mJ,xJ⟩ := p.cost
    obtain ⟨K,mK,xK⟩ := r.cost
    obtain ⟨e,eq⟩ := packing_add mJ mK far w
    have so : total b + total c ≤ (k:ℝ) * ∑ i ∈ J ∪ K, w i := by
      rw [eq,mul_add]
      exact add_le_add xJ xK
    simp only [total_append,Nat.cast_add,Nat.cast_one]
    rcases le_total (∑ i ∈ I, w i) (∑ i ∈ J ∪ K, w i) with h|h
    · refine ⟨J ∪ K,packing_mono e (union_subset left right),?_⟩
      rw [add_mul,one_mul]
      linarith only [xI,h,so]
    · refine ⟨I,packing_mono mI (filter_subset _ _),?_⟩
      rw [add_mul,one_mul]
      linarith only [xI,so,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem divide_ok (R : Rectangles) (w : Values) (k : ℕ) (room : s.card < 2^k) :
    Spec s R w k (divide R w k s) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at room
    have q : s.card = 0 := by omega
    rw [card_eq_zero.mp q]
    exact Spec.empty _ _ _
  | succ k ih =>
    rw [divide]
    by_cases ne : s.Nonempty
    · rw [ite_eq_left ne]
      obtain ⟨a,b⟩ := halves R ne room
      exact Spec.step (picked R ne)
        (line_ok _ _ _ le_rfl (fun _ m => (mem_filter.mp m).2))
        (ih a) (ih b)
    · rw [ite_eq_right ne,not_nonempty_iff_eq_empty.mp ne]
      exact Spec.empty _ _ _

end LineCover

end GridMW
