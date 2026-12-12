module

public import Layer.Algorithm

@[expose] public section

/-! One stored answer per pair of integer totals. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

variable {L : Finset IDs}

theorem retain_subset (w : Profits) (L : Finset IDs) : retain w L ⊆ L := by
  intro I hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
  have p : (L.filter fun X => totals w X = totals w Y).Nonempty :=
    ⟨Y,mem_filter.mpr ⟨hy,rfl⟩⟩
  simp only [dite_eq_left p]
  exact (mem_filter.mp p.choose_spec).1

theorem retain_total (w : Profits) {L : Finset IDs} {I : IDs} (h : I ∈ L) :
    ∃ Y ∈ retain w L, ∀ q, total w q Y = total w q I := by
  have p : (L.filter fun X => totals w X = totals w I).Nonempty :=
    ⟨I,mem_filter.mpr ⟨h,rfl⟩⟩
  refine ⟨p.choose,mem_image.mpr ⟨totals w I,mem_image_of_mem _ h,?_⟩,?_⟩
  · simp only [dite_eq_left p]
  · exact congrFun (mem_filter.mp p.choose_spec).2

theorem retain_card {w : Profits} {L : Finset IDs} {k : ℕ}
    (h : ∀ I ∈ L, ∀ q, total w q I ≤ k) : (retain w L).card ≤ (k+1)^2 := by
  let S := Fintype.piFinset (fun _ : Bool => range (k+1))
  have sub : L.image (totals w) ⊆ S := by
    intro z hz
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun q => mem_range.mpr (Nat.lt_succ_of_le (h _ hi q))
  have card : S.card = (k+1)^2 := by simp [S,Fintype.card_piFinset]
  exact card_image_le.trans ((card_le_card sub).trans card.le)

end Layer
