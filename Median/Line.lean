module

public import Median.Sums

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace LineCover

open MWISR

variable {s t u : Family} {R : Rectangles} {w : Values}
  {i j n k : ℕ} {p : Point} {P Q : Point → Prop}

/-! On a vertical line process intervals in decreasing order of their
bottom. Place the remaining demand at the current bottom. The cost in
each upper ray is witnessed by a packing contained in that ray. -/

def bottom (R : Rectangles) (t : Family) :=
  if h : t.Nonempty then (exists_min_image t (fun i => (R i).Y.lo) h).choose else 0

lemma lowest (R : Rectangles) (h : t.Nonempty) :
    bottom R t ∈ t ∧ ∀ i ∈ t, (R (bottom R t)).Y.lo ≤ (R i).Y.lo := by
  rw [bottom, dite_eq_left h]
  exact (exists_min_image t (fun i => (R i).Y.lo) h).choose_spec

def line (R : Rectangles) (w : Values) (x : ℝ) : ℕ → Family → Entries
  | 0,_ => []
  | n+1,t =>
    if t.Nonempty then
      let i := bottom R t
      let l := line R w x n (t.erase i)
      ((x,(R i).Y.lo),max 0 (w i - amount (R i).Hit l))::l
    else []

def High (P : ℝ → Prop) := ∀ x y, x ≤ y → P x → P y

structure LineSpec (t : Family) (R : Rectangles) (w : Values) (x : ℝ) (l : Entries) : Prop where
  count : l.length = t.card
  sites : ∀ e ∈ l, 0 ≤ e.2 ∧ ∃ j ∈ t, e.1 = (x,(R j).Y.lo)
  cover : Covers t R w l
  suffix : ∀ P : ℝ → Prop, High P →
    ∃ I ∈ packings t R, (∀ i ∈ I, P (R i).Y.lo) ∧
      amount (fun p => P p.2) l ≤ ∑ i ∈ I, w i

variable {x : ℝ} {l : Entries}

lemma LineSpec.empty (R : Rectangles) (w : Values) (x : ℝ) :
    LineSpec ∅ R w x [] := by
  refine ⟨rfl,by simp,by simp [Covers],?_⟩
  intro P _
  exact ⟨∅,nil_legal _ _,by simp,by simp [amount]⟩

lemma LineSpec.valid (h : LineSpec t R w x l) (sub : t ⊆ s)
    (source : ∃ i ∈ s, (R i).X.lo = x) : Valid s R l := by
  obtain ⟨i,m,rfl⟩ := source
  intro e me
  obtain ⟨nn,j,a,b⟩ := h.sites e me
  exact ⟨nn,(i,j),mem_product.mpr ⟨m,sub a⟩,b.symm⟩

lemma LineSpec.cheap (h : LineSpec t R w x l) :
    ∃ I ∈ packings t R, total l ≤ ∑ i ∈ I, w i := by
  obtain ⟨I,m,_,p⟩ := h.suffix (fun _ => True) (fun _ _ _ _ => trivial)
  exact ⟨I,m,p⟩

lemma LineSpec.part (h : LineSpec (t.erase i) R w x l)
    (min : ∀ j ∈ t, (R i).Y.lo ≤ (R j).Y.lo) (cross : (R i).X.Hit x) :
    amount (R i).Hit l + amount (fun p => (R i).Y.hi < p.2) l = total l := by
  apply split
  intro e me
  obtain ⟨_,j,mj,p⟩ := h.sites _ me
  have g := min _ (mem_of_mem_erase mj)
  rw [p]
  simp [MWISR.Box.Hit,MWISR.Seg.Hit,cross.1,cross.2,g]

lemma add_above {I : Family} (m : i ∈ t) (mi : I ∈ packings (t.erase i) R)
    (above : ∀ j ∈ I, (R i).Y.hi < (R j).Y.lo) :
    insert i I ∈ packings t R := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset m
    (Subset.trans (legal_sub mi) (erase_subset _ _))),?_⟩
  intro u a v b ne
  rcases mem_insert.mp a with rfl|a1 <;> rcases mem_insert.mp b with rfl|b1
  · exact False.elim (ne rfl)
  · rintro ⟨p,h,g⟩
    exact (above _ b1).not_ge (g.2.1.trans h.2.2)
  · rintro ⟨p,h,g⟩
    exact (above _ a1).not_ge (h.2.1.trans g.2.2)
  · exact (mem_filter.mp mi).2 u a1 v b1 ne

lemma LineSpec.prepend (h : LineSpec (t.erase i) R w x l) (mi : i ∈ t)
    (min : ∀ j ∈ t, (R i).Y.lo ≤ (R j).Y.lo) (cross : (R i).X.Hit x) :
    LineSpec t R w x (((x,(R i).Y.lo),max 0 (w i - amount (R i).Hit l))::l) := by
  let c := max 0 (w i - amount (R i).Hit l)
  have nc : 0 ≤ c := le_max_left _ _
  have hit : (R i).Hit (x,(R i).Y.lo) := ⟨cross,le_rfl,(R i).Y.good⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.length_cons,h.count,card_erase_add_one mi]
  · intro e me
    rcases List.mem_cons.mp me with rfl|m
    · exact ⟨nc,i,mi,rfl⟩
    · obtain ⟨u,j,a,b⟩ := h.sites _ m
      exact ⟨u,j,mem_of_mem_erase a,b⟩
  · intro j mj
    rw [amount]
    by_cases same : j = i
    · subst j
      rw [ite_eq_left hit]
      exact sub_le_iff_le_add.mp (le_max_right _ _)
    · apply (h.cover j (mem_erase.mpr ⟨same,mj⟩)).trans
      apply le_add_of_nonneg_left
      split_ifs <;> first | exact nc | exact le_rfl
  · intro P closed
    rw [amount]
    by_cases pay : P (R i).Y.lo ∧ 0 < w i - amount (R i).Hit l
    · obtain ⟨I,g,far,low⟩ := h.suffix (fun y => (R i).Y.hi < y)
        (fun _ _ b a => a.trans_le b)
      have ni : i ∉ I := fun m => (mem_erase.mp (legal_sub g m)).1 rfl
      refine ⟨insert i I,add_above mi g far,?_,?_⟩
      · intro j m
        exact closed _ _ (min j (legal_sub (add_above mi g far) m)) pay.1
      · rw [sum_insert ni,ite_eq_left pay.1,max_eq_right pay.2.le]
        have same : amount (fun p => P p.2) l = total l := by
          have b : ∀ e ∈ l, P e.1.2 := by
            intro e me
            obtain ⟨_,j,mj,e1⟩ := h.sites _ me
            rw [e1]
            exact closed _ _ (min _ (mem_of_mem_erase mj)) pay.1
          clear h low pay nc c
          induction l with
          | nil => rfl
          | cons e l ih =>
            have c1 := b e (by simp)
            have c2 := ih (fun z m => b z (List.mem_cons_of_mem _ m))
            simp only [total,amount,ite_true,c1] at c2 ⊢
            rw [c2]
        rw [same]
        linarith only [low,h.part min cross]
    · obtain ⟨I,g,top,low⟩ := h.suffix P closed
      refine ⟨I,packing_mono g (erase_subset _ _),top,?_⟩
      by_cases p : P (R i).Y.lo
      · have a : w i - amount (R i).Hit l ≤ 0 := le_of_not_gt fun l => pay ⟨p,l⟩
        rw [ite_eq_left p,max_eq_left a,zero_add]
        exact low
      · rw [ite_eq_right p,zero_add]
        exact low

theorem line_ok (R : Rectangles) (w : Values) (n : ℕ) (enough : t.card ≤ n)
    (cross : ∀ i ∈ t, (R i).X.Hit x) : LineSpec t R w x (line R w x n t) := by
  induction n generalizing t with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero enough)
    subst t
    exact LineSpec.empty _ _ _
  | succ n ih =>
    rw [line]
    by_cases h : t.Nonempty
    · rw [ite_eq_left h]
      obtain ⟨m,g⟩ := lowest R h
      have p := card_erase_add_one m
      exact (ih (t := t.erase (bottom R t)) (by omega)
        (fun j hj => cross j (mem_of_mem_erase hj))).prepend m g (cross _ m)
    · rw [ite_eq_right h,not_nonempty_iff_eq_empty.mp h]
      exact LineSpec.empty _ _ _

end LineCover

end GridMW
