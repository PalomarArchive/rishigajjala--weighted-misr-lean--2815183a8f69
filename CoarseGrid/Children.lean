module

public import CoarseGrid.Rank
public import Sweep.Core

@[expose] public section

/-! The children of a band are all the consecutive gaps of its cut set. -/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild.Axis

def edges (a : Axis) (I : Span) : Finset ℝ := insert I.lo (insert I.hi (a.lines I))

def children (a : Axis) (I : Span) : Finset Span :=
  (Sweep.spans (a.edges I)).filter fun J =>
    Stab a.G I ∧ J.within I ∧ ¬ Stab (a.lines I) J

variable {a : Axis} {I J K : Span}

lemma mem_children : J ∈ a.children I ↔ Ends (a.edges I) J ∧ Stab a.G I ∧
    J.within I ∧ ¬ Stab (a.lines I) J := by
  rw [children,mem_filter,Sweep.mem_spans]

lemma child_public (h : a.Fits) (e : Ends a.G I) (m : J ∈ a.children I) :
    Ends a.G J := by
  have sub : a.edges I ⊆ a.G :=
    insert_subset e.1 (insert_subset e.2 (fun _ g => (h.line_inside g).1))
  exact Sweep.span_sub_grid sub (mem_children.mp m).1

lemma child_rank (h : a.Fits) (m : J ∈ a.children I) : a.rank J < a.rank I := by
  obtain ⟨_,u,v,w⟩ := mem_children.mp m
  exact descends h u v w

lemma clean (m : J ∈ a.children I) : ¬ Stab (a.edges I) J := by
  obtain ⟨_,_,sub,gap⟩ := mem_children.mp m
  rintro ⟨z,h,e⟩
  rcases mem_insert.mp h with rfl | m
  · exact lt_irrefl _ (shup sub e).1
  rcases mem_insert.mp m with rfl | g
  · exact lt_irrefl _ (shup sub e).2
  exact gap ⟨z,g,e⟩

lemma child_overlap (u : J ∈ a.children I) (v : K ∈ a.children I)
    (m : Overlap J K) : J = K :=
  Sweep.span_antisymm (Sweep.span_unstabbed m (clean u) (mem_children.mp v).1)
    (Sweep.span_unstabbed (Sweep.over_symm m) (clean v) (mem_children.mp u).1)

lemma child_count (h : a.Fits) (cut : Stab a.G I) : (a.children I).card ≤ a.D := by
  refine le_trans ?_ ((card_insert_le I.lo (a.lines I)).trans (num_lines h cut))
  apply card_le_card_of_injOn Span.lo
  · intro J m
    obtain ⟨g,_,sub,_⟩ := mem_children.mp m
    rcases mem_insert.mp g.1 with l|k
    · exact mem_insert.mpr (.inl l)
    have neq : J.lo ≠ I.hi := (J.proper.trans_le sub.2).ne
    exact mem_insert_of_mem ((mem_insert.mp k).resolve_left neq)
  · intro J m K n eq
    exact child_overlap m n (Sweep.over_lo eq)

lemma child_cover (cut : Stab a.G I) (fit : J.within I) (avoid : ¬ Stab (a.lines I) J) :
    ∃ K ∈ a.children I, J.within K := by
  let X := (a.edges I).filter (fun z => z ≤ J.lo)
  let Y := (a.edges I).filter (fun z => J.hi ≤ z)
  have l : I.lo ∈ X := mem_filter.mpr ⟨mem_insert_self _ _,fit.1⟩
  have r : I.hi ∈ Y := mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),fit.2⟩
  let u := X.max' ⟨_,l⟩
  let v := Y.min' ⟨_,r⟩
  have mu : u ∈ X := max'_mem _ _
  have mv : v ∈ Y := min'_mem _ _
  have lm (z) (m : z ∈ X) : z ≤ u := le_max' _ _ m
  have rm (z) (m : z ∈ Y) : v ≤ z := min'_le _ _ m
  obtain ⟨g,p⟩ := mem_filter.mp mu
  obtain ⟨f,q⟩ := mem_filter.mp mv
  let K : Span := ⟨u,v,(p.trans_lt J.proper).trans_le q⟩
  refine ⟨K,mem_children.mpr ⟨⟨g,f⟩,cut,⟨lm _ l,rm _ r⟩,?_⟩,p,q⟩
  rintro ⟨z,hz,uz,zv⟩
  have ge : z ∈ a.edges I := mem_insert_of_mem (mem_insert_of_mem hz)
  rcases no_hit_side (show ¬J.hit z from fun t => avoid ⟨_,hz,t⟩) with t|t
  · exact zv.not_ge (rm _ (mem_filter.mpr ⟨ge,t⟩))
  · exact uz.not_ge (lm _ (mem_filter.mpr ⟨ge,t⟩))

lemma split (h : a.Fits) (cut : Stab a.G I) :
    Split a.D (a.children I) a.rank a.G I (a.children I) (a.lines I) := by
  refine ⟨child_count h cut,(num_lines h cut).le,fun _ g => h.line_inside g,
    fun _ m => ⟨m,(mem_children.mp m).2.2.1,child_rank h m⟩,
    fun _ m _ n => child_overlap m n,?_⟩
  intro J fit
  by_cases meet : Stab (a.lines I) J
  · exact .inl meet
  · exact .inr (child_cover cut fit meet)

end GridMW.CoarseBuild.Axis
