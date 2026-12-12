module

public import AxisParallelGuillotineCuts.Analysis.Shells
public import AxisParallelGuillotineCuts.Analysis.PlaceCopy
public import AxisParallelGuillotineCuts.Analysis.StaircaseHits
public import AxisParallelGuillotineCuts.Analysis.Assembly
public import AxisParallelGuillotineCuts.Analysis.HorizontalPackets

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine.Staircase
open AxisParallelGuillotineCuts.Guillotine Finset
noncomputable section
open Classical

/-- The copies, with their complete price certificates at the prescribed coordinates.
The hypotheses concern only the input family and the scale factor. -/
theorem build_copies (F : Finset Box) (C : ℕ) (hc : 16 ≤ C) :
    ∃ copies : Site (C^(g F)) → Finset Box, ∀ s,
      PlacedCopy F (host s.1 s.2) (fun j => interval C hc s.1 s.2 j) (copies s) := by
  classical
  have one (s : Site (C^(g F))) : ∃ T : Finset Box,
      PlacedCopy F (host s.1 s.2) (fun j => interval C hc s.1 s.2 j) T := by
    obtain ⟨d,i⟩ := s
    cases d with
    | false =>
      apply placeCopy_desc
      · exact fun j => intervals_inside hc false i j
      · exact fun j l jl => (intervals_order hc i (j:=j.val) (l:=l.val) jl).2
    | true =>
      apply placeCopy
      · exact fun j => intervals_inside hc true i j
      · exact fun j l jl => (intervals_order hc i (j:=j.val) (l:=l.val) jl).1
  choose cp hcp using one
  exact ⟨cp,hcp⟩

theorem saved_in_one_copy (F : Finset Box) (C : ℕ) (hc : 16 ≤ C)
    (S : Finset Box) (tree : Slicable (fun q => q ∈ S))
    (s : Site (C^(g F))) (T : Finset Box)
    (pc : PlacedCopy F (host s.1 s.2) (fun j => interval C hc s.1 s.2 j) T) :
    (S ∩ T).card + (hitLevels (fun r => r ∈ S) (C^(g F)) C (g F) s.1 s.2).card ≤ g F := by
  have cut := host_hit_abscissas (fun r => r ∈ S) (C^(g F)) C s.2 s.1
  obtain ⟨x,hx⟩ := cut
  apply pc.loss (S ∩ T) (Finset.inter_subset_right)
    (slicable_restrict tree (fun q hq => (Finset.mem_inter.mp hq).1))
  intro j hj
  have jj := (Finset.mem_filter.mp hj).2
  obtain ⟨lo,hi,avoids⟩ := hx j.val jj
  refine ⟨x j.val,?_,?_⟩
  · have conv : 3*((C*(C^j.val) : ℕ) : ℝ)/4 = far C j := by
      simp [far,near]; ring
    rw [conv] at hi
    change near C j < _ at lo
    obtain ⟨d,i⟩ := s
    cases d <;> simp only [interval, PriceInterval.Hit, Bool.false_eq_true, ite_true,
      ite_false, distance] at * <;> constructor <;> linarith
  · intro q hq
    obtain ⟨inS,inT⟩ := Finset.mem_inter.mp hq
    obtain ⟨_,_,bot,top⟩ := pc.inside q inT
    exact avoids q inS bot top

theorem copies_lower {N k : ℕ} (cp : Site N → Finset Box) (hopt : ∀ i, g (cp i) = k)
    (inside : ∀ i, ∀ q ∈ cp i, Within q (host i.1 i.2)) : 2*N*k ≤ g (assembled k cp) := by
  have lower := sum_g_le_of_separated_heights (univ : Finset (Site N)) cp
    (fun s => (host s.1 s.2).bot) (fun s => (host s.1 s.2).top)
    (fun s _ => (host s.1 s.2).height_pos)
    (fun s _ q hq => ⟨(inside s q hq).2.2.1.le,(inside s q hq).2.2.2.le⟩)
    (fun i _ j _ neq => (host_heights (show (i.1,i.2) ≠ (j.1,j.2) from neq)).imp
      (fun h => h.le) (fun h => h.le))
    (F := assembled k cp) (by
      intro i _ q hq
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))
  simpa [hopt,Site] using lower

end
end AxisParallelGuillotineCuts.Guillotine.Staircase
