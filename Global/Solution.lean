module

public import Global.Compare
public import Global.Table
public import Global.Average
public import Bands.Partition
public import Bands.Large

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-- Run the two orientations separately for each omitted residue. -/
def Board.first (A : Board) (f : Menu) (r : ℕ) :=
  matrix A (A.trial r) f A.scale.D A.outer

def Board.second (A : Board) (f : Menu) (r : ℕ) :=
  matrix A.turn (A.trial r) f A.scale.D A.outer.turn

def Board.results (A : Board) (f : Menu) : Finset IDSet :=
  (range A.scale.T).biUnion fun r => {A.first f r,A.second f r}

def Board.solve (A : Board) (f : Menu) := A.pick (A.results f)

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}
variable {f : Menu}

lemma first_mem (A : Board) (f : Menu) (hr : r < A.scale.T) :
    A.first f r ∈ A.results f :=
  mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_insert_self _ _⟩

lemma second_mem (A : Board) (f : Menu) (hr : r < A.scale.T) :
    A.second f r ∈ A.results f :=
  mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_insert_of_mem (mem_singleton_self _)⟩

lemma solved (h : A.Valid) (fc : MenuCorrect f) :
    A.Packing (A.solve f) A.outer := by
  have hn : (A.results f).Nonempty := ⟨_,first_mem A f h.scales.trials⟩
  obtain ⟨r,hr,m⟩ := mem_biUnion.mp (show A.solve f ∈ A.results f from A.pick_mem hn)
  have b := h.validTrial (mem_range.mp hr)
  rcases mem_insert.mp m with e|e
  · rw [e]
    exact (matrix_valid h b fc le_rfl _ h.enclosing (brefl _)).toPacking
  · rw [mem_singleton.mp e]
    exact (matrix_valid h.transpose b.transpose fc le_rfl _ h.transpose.enclosing
      (brefl _)).toPacking.transpose

theorem global_approximation (h : A.Valid) (fc : MenuCorrect f)
    (p : A.Packing F A.outer) (top : A.best ≤ A.W F)
    (price : A.cloud.total ≤ (A.scale.D:ℝ)^3 * A.W F)
    {ε : ℝ} (he : 0 < ε) (tune : 10*(2+ε)*A.scale.α ≤ ε) :
    A.W F / (2+ε) ≤ A.W (A.solve f) := by
  obtain ⟨r,hr,amount⟩ := h.retainedWeight p.sub top
  have b := h.validTrial hr
  let U := A.retained F r
  have sub : U ⊆ F := filter_subset _ _
  have pending (i : ℕ) (hi : i ∈ U) : 0 < (A.trial r).tag i :=
    (h.kept_iff hr (p.sub (sub hi))).mpr (mem_filter.mp hi).2
  have pu : A.Packing U A.outer := p.restrict sub (fun _ hi => p.fit _ (sub hi))
  have ans := compare h b pu Bands.partition bigTheorem (bellman h b fc)
    (bellman h.transpose b.transpose fc) pending price (h.monoW p.sub sub) amount he tune
  refine ans.trans (max_le ?_ ?_)
  · exact A.pick_max (first_mem _ _ hr)
  · exact A.pick_max (second_mem _ _ hr)

end GridMW
