module

public import Upper.Choices

@[expose] public section

/-!
# Number of nodes examined in a band construction

Counting the union of all bands alone would not bound repeated recursive
visits. Instead count the recursive calls with multiplicity. A split using
r anchors creates at most r+1 children, and the sum of their counts of
interior anchors drops by at least r. Nonleaves have r positive.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild.Axis

variable {a : Axis} {I J K : Span}

def visits (a : Axis) : ℕ → Span → ℕ
  | 0, _ => 1
  | n+1, I => 1 + ∑ J ∈ a.children I, visits a n J

lemma degree (a : Axis) (I : Span) : (a.children I).card ≤ (a.lines I).card + 1 := by
  refine le_trans ?_ (card_insert_le I.lo (a.lines I))
  apply card_le_card_of_injOn Span.lo
  · intro J m
    obtain ⟨g,_,sub,_⟩ := mem_children.mp m
    rcases mem_insert.mp g.1 with l|k
    · exact mem_insert.mpr (.inl l)
    have neq : J.lo ≠ I.hi := (J.proper.trans_le sub.2).ne
    exact mem_insert_of_mem ((mem_insert.mp k).resolve_left neq)
  · intro J m K n eq
    exact child_overlap m n (Sweep.over_lo eq)

lemma consumed (h : a.Fits) (I : Span) :
    (a.lines I).card + ∑ J ∈ a.children I, (a.interior J).card ≤ (a.interior I).card := by
  have apart : (↑(a.children I) : Set Span).PairwiseDisjoint a.interior := by
    intro J m K n ne
    exact disjoint_left.mpr fun x p q =>
      ne (child_overlap m n ⟨x,(mem_filter.mp p).2,(mem_filter.mp q).2⟩)
  have dis : Disjoint (a.lines I) ((a.children I).biUnion a.interior) := by
    refine disjoint_left.mpr ?_
    intro x m e
    obtain ⟨J,n,p⟩ := mem_biUnion.mp e
    exact (mem_children.mp n).2.2.2 ⟨x,m,(mem_filter.mp p).2⟩
  rw [← card_biUnion apart,← card_union_of_disjoint dis]
  apply card_le_card
  refine union_subset (fun _ m => mem_filter.mpr (h.line_inside m)) ?_
  intro x m
  obtain ⟨J,n,p⟩ := mem_biUnion.mp m
  obtain ⟨u,v⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨u,shup (mem_children.mp n).2.2.1 v⟩

theorem visits_sharp (h : a.Fits) (n : ℕ) (I : Span) :
    a.visits n I ≤ 2*(a.interior I).card + 1 := by
  induction n generalizing I with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits]
    by_cases cut : Stab a.G I
    · have charge : (∑ J ∈ a.children I, a.visits n J) ≤
          2 * (∑ J ∈ a.children I, (a.interior J).card) + (a.children I).card := by
        have b := sum_le_sum (s := a.children I) (fun J _ => ih J)
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at b
        exact b
      have e := consumed h I
      have d := degree a I
      have r := card_pos.mpr (lines_ne h cut)
      omega
    · have empty : a.children I = ∅ := eq_empty_of_forall_notMem
        (fun _ m => cut (mem_children.mp m).2.1)
      simp [empty]

theorem visits_bound (h : a.Fits) (n : ℕ) (I : Span) :
    a.visits n I ≤ 2*a.G.card+1 :=
  (visits_sharp h n I).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (card_filter_le _ _)) _)

lemma branch_count (a : Axis) (n : ℕ) (I : Span) :
    (a.tree n I).card ≤ a.visits n I := by
  induction n generalizing I with
  | zero => simp [tree,visits]
  | succ n ih =>
    rw [tree,visits,add_comm 1]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      (card_biUnion_le.trans (sum_le_sum (fun J _ => ih J))))

lemma edges_count (h : a.Fits) (I : Span) : (a.edges I).card ≤ a.G.card + 2 := by
  have num : (a.lines I).card ≤ a.G.card :=
    card_le_card (fun _ m => (h.line_inside m).1)
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ num)))

lemma gap_choices (h : a.Fits) (I : Span) :
    (Sweep.spans (a.edges I)).card ≤ (a.G.card+2)^2 :=
  (interval_count (a.edges I)).trans (Nat.pow_le_pow_left (edges_count h I) 2)

end GridMW.CoarseBuild.Axis
