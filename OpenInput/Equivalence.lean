module

public import OpenInput.Witness

@[expose] public section

/-!
# Preserving the conflict graph and the entire feasible region

Transport both witnesses for each point constraint. Only nonnegativity of
the coordinates is needed when extra labels cover the image point.
-/
open Classical Finset
noncomputable section
namespace MWISR.OpenInput
set_option autoImplicit false

variable {s : Family} {R : Rectangles} {f : ℕ → Seg} {i j : ℕ}
variable {X : Finset ℝ} {x y : ℝ} {I J : Seg}

variable {A B : ℕ → Point → Prop} {z : Values}

theorem Carries.meets (h : Carries s A B) (hi : i ∈ s) (hj : j ∈ s)
    (hm : ∃ p, A i p ∧ A j p) : ∃ q, B i q ∧ B j q := by
  obtain ⟨p,hp,hp'⟩ := hm
  obtain ⟨q,hq⟩ := h p
  exact ⟨q,hq i hi hp,hq j hj hp'⟩

theorem Carries.capacity (h : Carries s A B) (hn : ∀ i ∈ s, 0 ≤ z i)
    (cap : ∀ q, (∑ i ∈ s with B i q, z i) ≤ 1)
    (p : Point) : (∑ i ∈ s with A i p, z i) ≤ 1 := by
  obtain ⟨q,hq⟩ := h p
  apply le_trans _ (cap q)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨m,v⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,hq i m v⟩
  · exact fun i hi _ => hn _ (mem_filter.mp hi).1

theorem shrunk_meets (hR : ∀ k ∈ s, (R k).PositiveArea) (hi : i ∈ s) (hj : j ∈ s) :
    (shrunk s R i).Meets (shrunk s R j) ↔ (R i).InteriorMeets (R j) :=
  ⟨(shrunk_back hR).meets hi hj,(shrunk_forward s R).meets hi hj⟩

theorem widened_meets (R : Rectangles) (hi : i ∈ s) (hj : j ∈ s) :
    (widened s R i).Meets (widened s R j) ↔ (R i).Meets (R j) :=
  ⟨(widened_back s R).meets hi hj,(widened_forward s R).meets hi hj⟩

theorem shrunk_feas (hR : ∀ i ∈ s, (R i).PositiveArea) (z : Values) :
    Feas s (shrunk s R) z ↔ InteriorFeas s R z :=
  ⟨fun h => ⟨h.1,(shrunk_forward s R).capacity h.1 h.2⟩,
   fun h => ⟨h.1,(shrunk_back hR).capacity h.1 h.2⟩⟩

theorem widened_feas (s : Family) (R : Rectangles) (z : Values) :
    Feas s (widened s R) z ↔ Feas s R z :=
  ⟨fun h => ⟨h.1,(widened_forward s R).capacity h.1 h.2⟩,
   fun h => ⟨h.1,(widened_back s R).capacity h.1 h.2⟩⟩

private theorem conflict_congr {a b : ℕ → ℕ → Prop} (u : Family)
    (h : ∀ i ∈ s, ∀ j ∈ s, a i j ↔ b i j) :
    (u ⊆ s ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬a i j) ↔
    (u ⊆ s ∧ ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬b i j) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,fun i hi j hj ne m => e _ hi _ hj ne ((h _ (k hi) _ (k hj)).mpr m)⟩
  · rintro ⟨k,e⟩
    exact ⟨k,fun i hi j hj ne m => e _ hi _ hj ne ((h _ (k hi) _ (k hj)).mp m)⟩

theorem shrunk_packings (hR : ∀ i ∈ s, (R i).PositiveArea) :
    packings s (shrunk s R) = interiorPackings s R := by
  ext u
  simp only [packings,interiorPackings,mem_filter,mem_powerset]
  exact conflict_congr u fun _ hi _ hj => shrunk_meets hR hi hj

theorem widened_packings (s : Family) (R : Rectangles) :
    packings s (widened s R) = packings s R := by
  ext u
  simp only [packings,mem_filter,mem_powerset]
  exact conflict_congr (s := s) u fun _ hi _ hj => widened_meets R hi hj

end MWISR.OpenInput
