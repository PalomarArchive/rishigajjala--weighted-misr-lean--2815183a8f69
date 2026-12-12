module

public import Audit.Paper
public import OpenInput.Equivalence
public import Guillotine.ClosedSplits

@[expose] public section

/-! Relate the finite input to the point predicates in the public files.
The only weights passed to an algorithm off the list of labels are zero.
A closed encoding of interior conflicts will also preserve split tests. -/

noncomputable section
namespace Article
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false
open MWISR.OpenInput (shrink shrunk)
open GridMW (marker mark_mono mark_sep)

variable {F : Family} {c : Convention} {i j : ℕ} {U V : Labels} {w : Weights F}

def raw (F : Family) : MWISR.Rectangles := fun i =>
  let a := F.box i
  ⟨⟨a.left,a.right,a.orderX⟩,⟨a.bottom,a.top,a.orderY⟩⟩

def encode (c : Convention) (F : Family) : MWISR.Rectangles :=
  match c with
  | closed => raw F
  | .interior => shrunk F.ids (raw F)

theorem proper (h : Valid interior F) :
    ∀ i ∈ F.ids, (raw F i).PositiveArea := h rfl

theorem weights_nonneg (h : Nonnegative w) : ∀ i ∈ F.ids, 0 ≤ extend w i := by
  intro i hi
  simpa only [extend,dite_eq_left hi] using h i hi

theorem maximum_le {q : Finset Labels} {v : ℝ} (h : ∀ U ∈ q, weight w U ≤ v)
    (p : 0 ≤ v) : maximum w q ≤ v := by
  refine sup'_le _ _ ?_
  intro U m
  rcases mem_insert.mp m with rfl|e
  · simpa only [weight,sum_empty] using p
  exact h _ e

theorem mem_sets : U ∈ feasibleSets c F ↔ Packing c F U := by
  simp only [feasibleSets,mem_filter,mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem empty_pack (c : Convention) (F : Family) : Packing c F ∅ :=
  ⟨empty_subset _,by simp⟩

theorem le_opt (h : Packing c F U) (w : Weights F) : weight w U ≤ OPT c F w :=
  le_sup' (weight w) (mem_insert_of_mem (mem_sets.mpr h))

theorem attain_opt (c : Convention) (F : Family) (w : Weights F) :
    ∃ A, Packing c F A ∧ OPT c F w = weight w A := by
  obtain ⟨A,m,v⟩ := exists_mem_eq_sup' (insert_nonempty (∅ : Labels) (feasibleSets c F)) (weight w)
  refine ⟨A,?_,v⟩
  rcases mem_insert.mp m with rfl|e
  · exact empty_pack _ _
  exact mem_sets.mp e

theorem le_optg {r : Rule} (h : Packing c F U) (t : Slices r F U) (w : Weights F) :
    weight w U ≤ OPTg c r F w :=
  le_sup' (weight w) (mem_insert_of_mem (mem_filter.mpr ⟨mem_sets.mpr h,t⟩))

theorem attain_optg (c : Convention) (r : Rule) (F : Family) (w : Weights F) :
    ∃ A, Packing c F A ∧ Slices r F A ∧ OPTg c r F w = weight w A := by
  obtain ⟨A,m,v⟩ := exists_mem_eq_sup'
    (insert_nonempty (∅ : Labels) ((feasibleSets c F).filter (Slices r F))) (weight w)
  rcases mem_insert.mp m with rfl|e
  · exact ⟨_,empty_pack _ _,Slices.leaf (by simp),v⟩
  exact ⟨A,mem_sets.mp (mem_filter.mp e).1,(mem_filter.mp e).2,v⟩

theorem ones_count (sub : U ⊆ F.ids) : weight (ones F) U = U.card := by
  have e : (∑ i ∈ U, extend (ones F) i) = ∑ _i ∈ U, (1 : ℝ) := by
    refine sum_congr rfl ?_
    intro i hi
    simp only [extend,dite_eq_left (sub hi),ones]
  simp [weight,e]

private lemma inward {A B : MWISR.Seg} {X : Finset ℝ}
    (k : A.lo ∈ X) (l : B.lo ∈ X) (a : A.lo < A.hi) (b : B.lo < B.hi) :
    (shrink X A).hi < (shrink X B).lo ↔ A.hi ≤ B.lo := by
  simp only [shrink,dite_eq_left (And.intro k a),dite_eq_left (And.intro l b)]
  constructor
  · intro h
    by_contra! q
    linarith [mark_sep l q]
  · intro h
    linarith [mark_mono X h]

/-- This compares the actual positions of two sides, including equality.
It is stronger than just preserving which pairs of rectangles intersect. -/
theorem axis_iff (v : Valid c F) (hi : i ∈ F.ids) (hj : j ∈ F.ids) (d : Bool) :
    (Guillotine.closedAxis (encode c F) d i).hi <
      (Guillotine.closedAxis (encode c F) d j).lo ↔
      before (policy c) (endAt d (F.box i)) (startAt d (F.box j)) := by
  cases c with
  | closed => cases d <;> rfl
  | interior =>
    have x := proper v i hi
    have y := proper v j hj
    cases d <;> simp only [Guillotine.closedAxis,encode,shrunk,hi,hj,ite_true,
      Bool.false_eq_true,ite_false]
    · exact inward (MWISR.OpenInput.start_mem (fun i => (raw F i).Y) hi)
        (MWISR.OpenInput.start_mem _ hj) x.2 y.2
    · exact inward (MWISR.OpenInput.start_mem (fun i => (raw F i).X) hi)
        (MWISR.OpenInput.start_mem _ hj) x.1 y.1

private theorem box_test (A B : MWISR.Box) :
    ¬ A.Meets B ↔
     ((A.X.hi < B.X.lo ∨ B.X.hi < A.X.lo) ∨
      (A.Y.hi < B.Y.lo ∨ B.Y.hi < A.Y.lo)) := by
  constructor
  · intro h
    by_contra! q
    exact h ⟨(max A.X.lo B.X.lo,max A.Y.lo B.Y.lo),
      ⟨⟨le_max_left _ _,max_le A.X.good q.1.1⟩,le_max_left _ _,max_le A.Y.good q.2.1⟩,
      ⟨le_max_right _ _,max_le q.1.2 B.X.good⟩,le_max_right _ _,max_le q.2.2 B.Y.good⟩
  · rintro ((k|k)|(k|k)) ⟨_,a,b⟩
    · exact k.not_ge (b.1.1.trans a.1.2)
    · exact k.not_ge (a.1.1.trans b.1.2)
    · exact k.not_ge (b.2.1.trans a.2.2)
    · exact k.not_ge (a.2.1.trans b.2.2)

theorem apart_iff (v : Valid c F) (hi : i ∈ F.ids) (hj : j ∈ F.ids) :
    ¬ (encode c F i).Meets (encode c F j) ↔ Apart c (F.box i) (F.box j) := by
  rw [box_test]
  exact or_congr
    (or_congr (axis_iff v hi hj true) (axis_iff v hj hi true))
    (or_congr (axis_iff v hi hj false) (axis_iff v hj hi false))

theorem packed_iff (v : Valid c F) :
    U ∈ MWISR.packings F.ids (encode c F) ↔ Packing c F U := by
  simp only [MWISR.packings,mem_filter,mem_powerset]
  exact ⟨fun h => ⟨h.1,fun i a j b e => (apart_iff v (h.1 a) (h.1 b)).mp (h.2 i a j b e)⟩,
    fun h => ⟨h.1,fun i a j b e => (apart_iff v (h.1 a) (h.1 b)).mpr (h.2 i a j b e)⟩⟩

theorem same_sets (v : Valid c F) :
    feasibleSets c F = MWISR.packings F.ids (encode c F) := by
  ext U
  exact mem_sets.trans (packed_iff v).symm

end Article
