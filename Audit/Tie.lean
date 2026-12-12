module

public import Audit.Sharp

@[expose] public section

/-! One end/start tie changes the exact answer. Every rectangle is
closed-disjoint from the other three and all weights are one. -/
noncomputable section
namespace Article.Tie
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false

def box : ℕ → Rectangle
  | 0 => ⟨0,3,8,10,by norm_num,by norm_num⟩
  | 1 => ⟨1,2,11,14,by norm_num,by norm_num⟩
  | 2 => ⟨3,5,13,15,by norm_num,by norm_num⟩
  | _ => ⟨4,6,9,12,by norm_num,by norm_num⟩

def frame : Family := ⟨{0,1,2,3},fun i _ => box i⟩

lemma four : frame.ids.card = 4 := by decide +kernel

lemma labels {i : ℕ} (hi : i ∈ frame.ids) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  simpa [frame] using hi

lemma get {i : ℕ} (m : i ∈ frame.ids) : frame.box i = box i := by
  simp only [Family.box,dite_eq_left m]
  rfl

theorem proper : Valid interior frame := by
  intro _ i hi
  rw [get hi]
  rcases labels hi with rfl|rfl|rfl|rfl <;> norm_num [box]

theorem disjoint : Packing closed frame frame.ids := by
  refine ⟨Subset.rfl,?_⟩
  intro i a j b ne
  rw [get a,get b]
  rcases labels a with rfl|rfl|rfl|rfl <;>
    rcases labels b with rfl|rfl|rfl|rfl <;>
    first | exact absurd rfl ne | norm_num [Apart,policy,before,box]

theorem one_tie :
    ∀ i ∈ frame.ids, ∀ j ∈ frame.ids, ∀ d,
      endAt d (frame.box i) = startAt d (frame.box j) ↔ i = 0 ∧ j = 2 ∧ d = true := by
  intro i a j b d
  rw [get a,get b]
  rcases labels a with rfl|rfl|rfl|rfl <;>
    rcases labels b with rfl|rfl|rfl|rfl <;> cases d <;>
    norm_num [endAt,startAt,box]

private lemma pair {r : Rule} {i j : ℕ} (m : i ∈ frame.ids) (n : j ∈ frame.ids)
    (ne : i ≠ j) (h : before r (box i).top (box j).bottom) : Slices r frame {i,j} := by
  have e : ({i,j} : Labels) = {i} ∪ {j} := by simp
  rw [e]
  refine .cut false (by simp) (by simp) (by simp [ne]) ?_ (.leaf (by simp)) (.leaf (by simp))
  simp only [mem_singleton,forall_eq,get m,get n,endAt,startAt,Bool.false_eq_true,ite_false]
  exact h

/-- Vertical cut at 3, followed by a horizontal cut in each child. -/
theorem weak_tree : Slices boundary frame frame.ids := by
  have p : Slices boundary frame {0,1} :=
    pair (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [before,box])
  have q : Slices boundary frame {3,2} :=
    pair (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [before,box])
  have e : frame.ids = ({0,1} : Labels) ∪ {3,2} := by decide +kernel
  rw [e]
  refine .cut true (by simp) (by simp) (by simp) ?_ p q
  intro i a j b
  have ai : i ∈ frame.ids := e.symm ▸ mem_union_left ({3,2} : Labels) a
  have bj : j ∈ frame.ids := e.symm ▸ mem_union_right ({0,1} : Labels) b
  rw [get ai,get bj]
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    norm_num [before,endAt,startAt,box]

/-- Remove label 2. A strict first cut is then possible between 3 and 4. -/
theorem three_tree : Slices gap frame {0,1,3} := by
  have p : Slices gap frame {0,1} :=
    pair (by decide +kernel) (by decide +kernel) (by decide) (by norm_num [before,box])
  have e : ({0,1,3} : Labels) = {0,1} ∪ {3} := by decide
  rw [e]
  refine .cut true (by simp) (by simp) (by simp) ?_ p (.leaf (by simp))
  intro i a j b
  obtain rfl := mem_singleton.mp b
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl <;> norm_num [before,endAt,startAt,Family.box,frame,box]

/-- A connected chain of overlapping projections on an axis must all
remain on one side of a strict cut perpendicular to that axis. -/
private theorem blocked {U V : Labels} {d : Bool}
    (cover : frame.ids = U ∪ V) (u : U.Nonempty) (v : V.Nonempty)
    (dis : Disjoint U V)
    (cut : ∀ i ∈ U, ∀ j ∈ V, before gap (endAt d (frame.box i)) (startAt d (frame.box j))) :
    False := by
  have together (i j : ℕ) (hi : i ∈ frame.ids) (hj : j ∈ frame.ids)
      (a : startAt d (box j) ≤ endAt d (box i))
      (b : startAt d (box i) ≤ endAt d (box j)) : i ∈ U ↔ j ∈ U := by
    have mi := mem_union.mp (cover ▸ hi : i ∈ U ∪ V)
    have mj := mem_union.mp (cover ▸ hj : j ∈ U ∪ V)
    constructor
    · intro h
      refine mj.resolve_right ?_
      intro hv
      have t := cut i h j hv
      rw [get hi,get hj] at t
      exact a.not_gt t
    · intro h
      refine mi.resolve_right ?_
      intro hv
      have t := cut j h i hv
      rw [get hi,get hj] at t
      exact b.not_gt t
  have h0 : 0 ∈ frame.ids := by decide +kernel
  have h1 : 1 ∈ frame.ids := by decide +kernel
  have h2 : 2 ∈ frame.ids := by decide +kernel
  have h3 : 3 ∈ frame.ids := by decide +kernel
  have all (i : ℕ) (hi : i ∈ frame.ids) : i ∈ U ↔ 0 ∈ U := by
    cases d with
    | false =>
      have e := together 3 0 h3 h0 (by norm_num [box,startAt,endAt]) (by norm_num [box,startAt,endAt])
      have f := together 1 3 h1 h3 (by norm_num [box,startAt,endAt]) (by norm_num [box,startAt,endAt])
      have g := together 2 1 h2 h1 (by norm_num [box,startAt,endAt]) (by norm_num [box,startAt,endAt])
      rcases labels hi with rfl|rfl|rfl|rfl
      · rfl
      · exact f.trans e
      · exact g.trans (f.trans e)
      · exact e
    | true =>
      have e := together 1 0 h1 h0 (by norm_num [box,startAt,endAt]) (by norm_num [box,startAt,endAt])
      have f := together 2 0 h2 h0 (by norm_num [box,startAt,endAt]) (by norm_num [box,startAt,endAt])
      have g := together 3 2 h3 h2 (by norm_num [box,startAt,endAt]) (by norm_num [box,startAt,endAt])
      rcases labels hi with rfl|rfl|rfl|rfl
      · rfl
      · exact e
      · exact f
      · exact g.trans f
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  have mi : i ∈ frame.ids := cover.symm ▸ mem_union_left V hi
  have mj : j ∈ frame.ids := cover.symm ▸ mem_union_right U hj
  exact disjoint_left.mp dis ((all j mj).mpr ((all i mi).mp hi)) hj

theorem no_strict_tree : ¬ Slices gap frame frame.ids := by
  intro h
  generalize eq : frame.ids = U at h
  cases h with
  | leaf small => rw [← eq,four] at small; omega
  | cut d a b k t _ _ => exact blocked eq a b k t

theorem different_optima :
    OPT closed frame (ones frame) = 4 ∧
    OPTg closed boundary frame (ones frame) = 4 ∧
    OPTg closed gap frame (ones frame) = 3 ∧
    weight (ones frame) (dp closed frame (ones frame)) = 3 := by
  have a : OPT closed frame (ones frame) = 4 := by
    rw [all_opt disjoint,four]
    norm_num
  have b : OPTg closed boundary frame (ones frame) = 4 := by
    refine le_antisymm ((optimum_order _ _ _).2.trans_eq a) ?_
    have h := le_optg disjoint weak_tree (ones frame)
    rw [ones_count disjoint.1,four] at h
    exact_mod_cast h
  have c : OPTg closed gap frame (ones frame) = 3 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨U,p,t,e⟩ := attain_optg closed gap frame (ones frame)
      have ss : U ⊂ frame.ids :=
        ⟨p.1,fun h => no_strict_tree ((Subset.antisymm p.1 h) ▸ t)⟩
      have k := card_lt_card ss
      rw [four] at k
      rw [e,ones_count p.1]
      exact_mod_cast (show U.card ≤ 3 by omega)
    · have sub : ({0,1,3} : Labels) ⊆ frame.ids := by decide +kernel
      have p : Packing closed frame {0,1,3} :=
        ⟨sub,fun i hi j hj ne => disjoint.2 i (sub hi) j (sub hj) ne⟩
      have h := le_optg p three_tree (ones frame)
      rw [ones_count sub,show ({0,1,3} : Labels).card = 3 by decide] at h
      exact_mod_cast h
  have valid : Valid closed frame := by intro h; cases h
  have nn : Nonnegative (ones frame) := fun _ _ => zero_le_one
  exact ⟨a,b,c,(exact_policy _ _ valid _ nn).2.2.trans c⟩

end Article.Tie
