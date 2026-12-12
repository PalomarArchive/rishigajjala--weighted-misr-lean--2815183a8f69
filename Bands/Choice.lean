module

public import Bands.Vertical

@[expose] public section

/-!
# A median and its surrounding cheap vertical probes

These lemmas are shared by the two rules, cutting a large box and
constructing protected boxes in a small box.
-/
noncomputable section
open Classical Finset CutCount
namespace Bands

structure Median {α : Type} (s : Finset α) (f : α → ℝ) (z : ℝ) : Prop where
  chosen : ∃ i ∈ s, f i = z
  left : 2 * (s.filter (fun i => f i < z)).card ≤ s.card
  right : 2 * (s.filter (fun i => z < f i)).card ≤ s.card

lemma median {α : Type} (s : Finset α) (f : α → ℝ) (ne : s.Nonempty) :
    ∃ z, Median s f z := by
  let E (z : ℝ) := s.filter (fun i => f i ≤ z)
  let T := s.filter (fun i => s.card ≤ 2 * (E (f i)).card)
  obtain ⟨j,hj,maximal⟩ := exists_max_image s f ne
  have all : E (f j) = s := filter_true_of_mem maximal
  have nj : j ∈ T := mem_filter.mpr ⟨hj, by rw [all]; omega⟩
  obtain ⟨i,hi,minimal⟩ := exists_min_image T f ⟨j,nj⟩
  obtain ⟨si,le⟩ := mem_filter.mp hi
  refine ⟨f i,⟨i,si,rfl⟩,?_,?_⟩
  · let A := s.filter (fun k => f k < f i)
    by_cases h : A.Nonempty
    · obtain ⟨k,ma,hm⟩ := exists_max_image A f h
      obtain ⟨sk,lt⟩ := mem_filter.mp ma
      have sub : A ⊆ E (f k) :=
        fun l ml => mem_filter.mpr ⟨(mem_filter.mp ml).1,hm l ml⟩
      have few : 2 * (E (f k)).card < s.card := by
        apply lt_of_not_ge
        intro e
        exact lt.not_ge (minimal k (mem_filter.mpr ⟨sk,e⟩))
      exact (Nat.mul_le_mul_left 2 (card_le_card sub)).trans few.le
    · change 2*A.card ≤ s.card
      simp [not_nonempty_iff_eq_empty.mp h]
  · have h := card_filter_add_card_filter_not (s := s) (fun k => f k ≤ f i)
    simp only [not_le] at h
    unfold E at le
    omega

lemma Median.left_card {α : Type} {s t : Finset α} {f : α → ℝ} {z : ℝ}
    (med : Median s f z) (sub : t ⊆ s) (less : ∀ i ∈ t, f i < z) :
    2 * t.card ≤ s.card :=
  (Nat.mul_le_mul_left _ (card_le_card
    (show t ⊆ s.filter (fun i => f i < z) from
      fun i hi => mem_filter.mpr ⟨sub hi,less i hi⟩))).trans med.left

lemma Median.right_card {α : Type} {s t : Finset α} {f : α → ℝ} {z : ℝ}
    (med : Median s f z) (sub : t ⊆ s) (more : ∀ i ∈ t, z < f i) :
    2 * t.card ≤ s.card :=
  (Nat.mul_le_mul_left _ (card_le_card
    (show t ⊆ s.filter (fun i => z < f i) from
      fun i hi => mem_filter.mpr ⟨sub hi,more i hi⟩))).trans med.right

def Low (rect : ℕ → Box) (w : ℕ → ℝ) (F : Finset ℕ) (L x : ℝ) :=
  L * (∑ i ∈ F with (rect i).X.hit x, w i) ≤ ∑ i ∈ F, w i

structure Bracket (G : Finset ℝ) (P : Box) (rect : ℕ → Box) (w : ℕ → ℝ)
    (F : Finset ℕ) (L z a b : ℝ) : Prop where
  between : Between P a b
  left : a = P.X.lo ∨ a ∈ G
  right : b = P.X.hi ∨ b ∈ G
  le : a ≤ z
  ge : z ≤ b
  openMid : a < b → a < z ∧ z < b
  lowL : Low rect w F L a
  lowR : Low rect w F L b
  high : ∀ x ∈ G, a < x → x < b → ¬Low rect w F L x

lemma bracket (G : Finset ℝ) (P : Box) (rect : ℕ → Box) (w : ℕ → ℝ)
    (F : Finset ℕ) (L z : ℝ) (hz : P.X.hit z)
    (fit : ∀ i ∈ F, (rect i).within P) (pos : ∀ i ∈ F, 0 ≤ w i) :
    ∃ a b, Bracket G P rect w F L z a b := by
  let U := G.filter fun x => P.X.hit x ∧ Low rect w F L x
  let A := insert P.X.lo (U.filter fun x => x ≤ z)
  let B := insert P.X.hi (U.filter fun x => z ≤ x)
  have l : P.X.lo ∈ A := mem_insert_self _ _
  have r : P.X.hi ∈ B := mem_insert_self _ _
  let a := A.max' ⟨_,l⟩
  let b := B.min' ⟨_,r⟩
  have ma : a ∈ A := max'_mem _ _
  have mb : b ∈ B := min'_mem _ _
  have left (x) (h : x ∈ A) : x ≤ a := le_max' A x h
  have right (x) (h : x ∈ B) : b ≤ x := min'_le B x h
  have wa : Low rect w F L P.X.lo := by
    have no : (F.filter fun i => (rect i).X.hit P.X.lo) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi e => lt_irrefl _ (shup (fit i hi).1 e).1)
    unfold Low
    rw [no,sum_empty,mul_zero]
    exact sum_nonneg pos
  have wb : Low rect w F L P.X.hi := by
    have no : (F.filter fun i => (rect i).X.hit P.X.hi) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi e => lt_irrefl _ (shup (fit i hi).1 e).2)
    unfold Low
    rw [no,sum_empty,mul_zero]
    exact sum_nonneg pos
  have ha : a ≤ z ∧ (a = P.X.lo ∨ a ∈ G) ∧ Low rect w F L a := by
    rcases mem_insert.mp ma with e | h
    · rw [e]
      exact ⟨hz.1.le,.inl rfl,wa⟩
    · obtain ⟨m,le⟩ := mem_filter.mp h
      obtain ⟨g,_,low⟩ := mem_filter.mp m
      exact ⟨le,.inr g,low⟩
  have hb : z ≤ b ∧ (b = P.X.hi ∨ b ∈ G) ∧ Low rect w F L b := by
    rcases mem_insert.mp mb with e | h
    · rw [e]
      exact ⟨hz.2.le,.inl rfl,wb⟩
    · obtain ⟨m,ge⟩ := mem_filter.mp h
      obtain ⟨g,_,low⟩ := mem_filter.mp m
      exact ⟨ge,.inr g,low⟩
  refine ⟨a,b,⟨left _ l,ha.1.trans hb.1,right _ r⟩,ha.2.1,hb.2.1,
    ha.1,hb.1,?_,ha.2.2,hb.2.2,?_⟩
  · intro ab
    constructor
    · refine lt_of_le_of_ne ha.1 ?_
      intro e
      have g := ha.2.1.resolve_left (fun f => hz.1.ne (f.symm.trans e))
      have m : a ∈ U := mem_filter.mpr ⟨g,e.symm ▸ hz,ha.2.2⟩
      exact ab.not_ge (right a (mem_insert_of_mem (mem_filter.mpr ⟨m,e.ge⟩)))
    · refine lt_of_le_of_ne hb.1 ?_
      intro e
      have g := hb.2.1.resolve_left (fun f => hz.2.ne (e.trans f))
      have m : b ∈ U := mem_filter.mpr ⟨g,e ▸ hz,hb.2.2⟩
      exact ab.not_ge (left b (mem_insert_of_mem (mem_filter.mpr ⟨m,e.ge⟩)))
  · intro x hx ltx xlt cheap
    have m : x ∈ U := mem_filter.mpr ⟨hx,⟨(left _ l).trans_lt ltx,
      xlt.trans_le (right _ r)⟩,cheap⟩
    rcases le_total x z with h|h
    · exact ltx.not_ge (left x (mem_insert_of_mem (mem_filter.mpr ⟨m,h⟩)))
    · exact xlt.not_ge (right x (mem_insert_of_mem (mem_filter.mpr ⟨m,h⟩)))

end Bands
