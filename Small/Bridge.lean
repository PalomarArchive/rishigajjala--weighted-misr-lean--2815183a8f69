module

public import Small.Search
public import Separator.Solution
public import Sweep.Solution
public import Net.Solution

@[expose] public section

/-!
# Separator witnesses for the finite menu

A comparison packing of ordinary and protected entries defines a
good trial. The search tests the same finite menu without knowing
that packing or the vertical ranks.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

variable {B : Problem} {p : Plan B} {D : PackingGrid.Plane} {U I V C : Ids}
  {rank : Span → ℕ} {T : Finset Box} {n : ℕ}

abbrev GoodTrial (p : Plan B) (I : Ids) (T : Finset Box) :=
  Witness (p.grid false) (p.grid true) B.Q (I \ B.prot) (I ∩ B.prot) B.rect
    (fun i => (B.w false i : ℝ)) p.q p.budget T

theorem good_trial (b : Valid B D U rank) (g : On B p.grid I) (v : I ⊆ live B U)
    (pack : Pack B I) (many : 2 ≤ (I \ B.prot).card) :
    ∃ T ∈ p.menu, GoodTrial p I T := by
  have sub := v.trans (live_sub B U)
  have u : (I ∩ B.prot).image B.rect ⊆ (U ∩ B.prot).image B.rect :=
    image_subset_image (inter_subset_inter sub (Subset.refl _))
  have lam : Sweep.Laminar B.d rank ((I ∩ B.prot).image B.rect) :=
    ⟨fun _ h => b.bands.levels _ (u h),
      fun _ h _ j => b.bands.nested _ (u h) _ (u j),
      fun _ h _ j => b.bands.strict _ (u h) _ (u j)⟩
  have found : ∃ T, GoodTrial p I T := by
    refine separator_bound (k := 4*8^B.d) (d := B.d)
      (by change 0 < 4*8^B.d; positivity) (Sweep.sweepBound B.d) Net.rectSep
      (p.grid false) (p.grid true) B.Q (I \ B.prot) (I ∩ B.prot) B.rect
      (fun i => (B.w false i : ℝ)) rank p.q p.h (on_grid.mp p.board) p.small p.large many ?_
      (disjoint_of_subset_right inter_subset_right sdiff_disjoint) ?_ ?_ lam
    · exact fun i hi => Nat.cast_pos.mpr (b.positive v i hi)
    · rw [sdiff_union_inter]
      exact fun i hi => ⟨b.fit i (sub hi),on_grid.mp (g i hi)⟩
    rw [sdiff_union_inter]
    exact pack
  obtain ⟨T,w⟩ := found
  exact ⟨T,p.admissible w.small w.onGrid,w⟩

theorem GoodTrial.fewer (w : GoodTrial p I T) (b : Valid B D U rank) (v : V ⊆ U)
    (h : C ∈ parts B V T) (en : Enough (n+1) (I \ B.prot).card) :
    Enough n ((I ∩ C) \ B.prot).card := by
  rw [inter_comm I C,inter_sdiff_assoc]
  apply en.step
  have e := component h
  exact w.balanced C (fun i hi => ⟨b.fit i (v (part_sub h hi)),
    (mem_filter.mp (e.sub hi)).2⟩) e.connected

theorem GoodTrial.intact_total (w : GoodTrial p I T) (b : Valid B D U rank) (v : V ⊆ U)
    (s : I ⊆ V) :
    Layer.total B.w true (I ∩ survivors B V T) = Layer.total B.w true I := by
  apply sum_subset inter_subset_left
  intro i hi hn
  apply (b.weights i (v (s hi))).2
  intro ip
  exact hn (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨s hi,w.intact i (mem_inter.mpr ⟨hi,ip⟩)⟩⟩)

theorem GoodTrial.lost_total (w : GoodTrial p I T) (b : Valid B D U rank) (v : V ⊆ U)
    (s : I ⊆ V) :
    (p.q:ℝ) * ((Layer.total B.w false I : ℝ) -
      Layer.total B.w false (I ∩ survivors B V T)) ≤ Layer.total B.w false I := by
  let O := I \ B.prot
  let J := I ∩ survivors B V T
  have sub : J ⊆ I := inter_subset_left
  have bad : (O.filter fun i => ¬Survives T (B.rect i)) = O \ (J \ B.prot) := by
    ext i
    constructor
    · intro h
      obtain ⟨hi,hn⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨hi,fun z =>
        hn (mem_filter.mp (mem_inter.mp (mem_sdiff.mp z).1).2).2⟩
    intro h
    obtain ⟨hi,hn⟩ := mem_sdiff.mp h
    obtain ⟨ii,ip⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨hi,fun sv => hn (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨ii,mem_filter.mpr ⟨s ii,sv⟩⟩,ip⟩)⟩
  have split : Layer.total B.w false (O \ (J \ B.prot)) +
      Layer.total B.w false (J \ B.prot) = Layer.total B.w false O :=
    sum_sdiff (sdiff_subset_sdiff sub (Subset.refl _))
  have real : (Layer.total B.w false (O \ (J \ B.prot)) : ℝ) =
      Layer.total B.w false O - (Layer.total B.w false (J \ B.prot) : ℝ) := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add,split]
  have h := w.cheap
  rw [bad,← Nat.cast_sum,← Nat.cast_sum] at h
  change (p.q : ℝ) * Layer.total B.w false (O \ (J \ B.prot)) ≤
    Layer.total B.w false O at h
  rw [real,b.ord (s.trans v),b.ord (sub.trans (s.trans v))] at h
  exact h

end Short
