module

public import AxisParallelGuillotineCuts.Analysis.Geometry.Guillotine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section
open Classical Finset

/-- Join two optimal cutting trees by a horizontal cut. -/
theorem g_join_horiz {A B : Finset Box} (y : ℝ)
    (lo : ∀ r ∈ A, r.top ≤ y) (hi : ∀ r ∈ B, y ≤ r.bot) :
    g A + g B ≤ g (A ∪ B) := by
  obtain ⟨U,ua,su,cu⟩ := exists_optimum A
  obtain ⟨V,vb,sv,cv⟩ := exists_optimum B
  have dis : Disjoint U V := Finset.disjoint_left.mpr (fun r hU hV =>
    (not_le_of_gt r.height_pos) ((lo r (ua hU)).trans (hi r (vb hV))))
  rw [←cu, ←cv, ← Finset.card_union_of_disjoint dis]
  apply le_g (Finset.union_subset_union ua vb)
  have h := Slicable.horiz y (fun r (hr : r ∈ U) => lo r (ua hr))
    (fun r (hr : r ∈ V) => hi r (vb hr)) su sv
  simpa only [Finset.mem_union] using h

/-- All packet optima can be saved together when their containing horizontal
strips have pairwise disjoint interiors. No ambient packing is needed. -/
theorem sum_g_le_biUnion_of_separated_heights {ι : Type*}
    (I : Finset ι) (copy : ι → Finset Box) (bot top : ι → ℝ)
    (positive : ∀ i ∈ I, bot i < top i)
    (host : ∀ i ∈ I, ∀ r ∈ copy i, bot i ≤ r.bot ∧ r.top ≤ top i)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → top i ≤ bot j ∨ top j ≤ bot i) :
    (∑ i ∈ I, g (copy i)) ≤ g (I.biUnion copy) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases non : I.Nonempty
    · obtain ⟨i, hi, maxBot⟩ := I.exists_max_image bot non
      let J := I.erase i
      have sub : J ⊆ I := Finset.erase_subset _ _
      have hind := ih J (Finset.erase_ssubset hi)
        (fun j hj => positive j (sub hj)) (fun j hj => host j (sub hj))
        (fun j hj k hk => sep j (sub hj) k (sub hk))
      have below : ∀ r ∈ J.biUnion copy, r.top ≤ bot i := by
        intro r hr
        obtain ⟨j, hj, hcopy⟩ := Finset.mem_biUnion.mp hr
        have different : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases sep j (sub hj) i hi different with h | h
        · exact (host j (sub hj) r hcopy).2.trans h
        · exact (not_le_of_gt (positive i hi) (h.trans (maxBot j (sub hj)))).elim
      have joined := g_join_horiz (bot i) below (fun r hr => (host i hi r hr).1)
      have decomp : I.biUnion copy = J.biUnion copy ∪ copy i := by
        rw [← Finset.insert_erase hi, Finset.biUnion_insert, Finset.union_comm]
      rw [decomp, ← Finset.sum_erase_add _ _ hi]
      exact (Nat.add_le_add_right hind _).trans joined
    · simp [Finset.not_nonempty_iff_eq_empty.mp non]

/-- The joined cutting tree also certifies the lower bound in any containing family. -/
theorem sum_g_le_of_separated_heights {ι : Type*}
    (I : Finset ι) (copy : ι → Finset Box) (bot top : ι → ℝ)
    (positive : ∀ i ∈ I, bot i < top i)
    (host : ∀ i ∈ I, ∀ r ∈ copy i, bot i ≤ r.bot ∧ r.top ≤ top i)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → top i ≤ bot j ∨ top j ≤ bot i)
    {F : Finset Box} (sub : ∀ i ∈ I, copy i ⊆ F) :
    (∑ i ∈ I, g (copy i)) ≤ g F :=
  (sum_g_le_biUnion_of_separated_heights I copy bot top positive host sep).trans
    (g_mono (Finset.biUnion_subset.mpr sub))

end
end AxisParallelGuillotineCuts.Guillotine
