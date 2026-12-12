module

public import MWISR.Base
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
The point relaxation has a maximizer. We may set every coordinate outside
the finite input to zero. All point constraints are closed, so intersecting
them with the compact cube gives a compact feasible region.
-/

noncomputable section
open Classical Finset
namespace MWISR

namespace PackingLP

/-- A maximizer among all feasible vectors. -/
def Optimal (s : Family) (R : Rectangles) (c x : Values) : Prop :=
  Feas s R x ∧ ∀ y : Values, Feas s R y → gain s c y ≤ gain s c x

lemma corner (r : Box) : r.Hit (r.X.lo, r.Y.lo) :=
  ⟨⟨le_rfl, r.X.good⟩, ⟨le_rfl, r.Y.good⟩⟩

private lemma coord_le_one {s : Family} {R : Rectangles} {x : Values}
    (hx : Feas s R x) {i : ℕ} (hi : i ∈ s) : x i ≤ 1 := by
  let p := ((R i).X.lo, (R i).Y.lo)
  have hi' : i ∈ s.filter (fun j => (R j).Hit p) := mem_filter.mpr ⟨hi, corner _⟩
  exact (single_le_sum (fun j hj => hx.1 j (mem_filter.mp hj).1) hi').trans (hx.2 p)

/-- Attainment holds for real input, allowing repeated and degenerate rectangles. -/
theorem exists_optimal (s : Family) (R : Rectangles) (c : Values) :
    ∃ x : Values, Optimal s R c x := by
  let cube : Set Values := {x | ∀ i : ℕ, x i ∈ Set.Icc (0 : ℝ) 1}
  let cut : Set Values := {x | ∀ p : Point, (∑ i ∈ s with (R i).Hit p, x i) ≤ 1}
  have hcube : IsCompact cube :=
    isCompact_pi_infinite (X := fun _ : ℕ => ℝ) (s := fun _ => Set.Icc 0 1)
      (fun _ => isCompact_Icc)
  have hcut : IsClosed cut := by
    unfold cut
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro p
    apply isClosed_le _ continuous_const
    exact continuous_finsetSum _ (fun i _ => continuous_apply i)
  have hn : (cube ∩ cut).Nonempty := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i
      exact ⟨le_rfl, zero_le_one⟩
    · intro p
      simp
  have hcont : Continuous (gain s c) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨x, hmem, hmax⟩ := (hcube.inter_right hcut).exists_isMaxOn hn hcont.continuousOn
  refine ⟨x, ⟨fun i _ => (hmem.1 i).1, hmem.2⟩, ?_⟩
  intro y hy
  let z : Values := fun i => if i ∈ s then y i else 0
  have hz : z ∈ cube ∩ cut := by
    constructor
    · intro i
      by_cases hi : i ∈ s
      · simpa only [z, ite_eq_left hi] using
          (show y i ∈ Set.Icc (0 : ℝ) 1 from ⟨hy.1 i hi, coord_le_one hy hi⟩)
      · simp [z, hi]
    · intro p
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (hy.2 p)
      intro i hi
      simp [z, (mem_filter.mp hi).1]
  refine le_trans (le_of_eq ?_) (hmax hz)
  unfold gain
  exact sum_congr rfl (fun i hi => by simp [z, hi])

/-- The feasible singleton at i bounds that rectangle’s profit by the optimum. -/
lemma one_profit_le {s : Family} {R : Rectangles} {c x : Values}
    (hx : Optimal s R c x) {i : ℕ} (hi : i ∈ s) : c i ≤ gain s c x := by
  let y : Values := fun j => if j = i then 1 else 0
  have hy : Feas s R y := by
    constructor
    · intro j _
      unfold y
      split <;> norm_num
    · intro p
      unfold y
      rw [sum_ite_eq']
      split <;> norm_num
  have hg : gain s c y = c i := by
    unfold gain
    rw [sum_eq_single_of_mem i hi]
    · simp [y]
    · intro j _ hji
      simp [y, hji]
  exact hg.symm.le.trans (hx.2 y hy)

end PackingLP
end MWISR
