module

public import Separator.Neighborhood

@[expose] public section

/-!
# Weighting each face by its number of assigned ordinary labels

A surviving component meeting a selected face is entirely inside it.
All other surviving components are controlled by the graph separator.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short.Tile

variable {gx gy : Finset ℝ} {Q : Box} {S P F D : Finset Box}
  {O C : Ids} {R : Rect}

def votes (O : Ids) (f : ℕ → Box) (T : Box) : ℝ :=
  ((O.filter fun i => f i = T).card : ℝ)

private theorem total {f : ℕ → Box} (owns : ∀ i ∈ O, f i ∈ F) :
    (∑ T ∈ F, votes O f T) = O.card := by
  have h := sum_fiberwise_of_maps_to owns (fun _ => (1 : ℝ))
  simpa [votes] using h

private theorem tally {f : ℕ → Box} (owns : ∀ i ∈ O, f i ∈ F ∧ (R i).meets (f i))
    (C : Ids) : ((C ∩ O).card : ℝ) ≤ ∑ T ∈ incident F R C, votes O f T := by
  have h : ∀ i ∈ C ∩ O, f i ∈ incident F R C := by
    intro i hi
    obtain ⟨hc,ho⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨(owns i ho).1,i,hc,(owns i ho).2⟩
  rw [← total h]
  exact sum_le_sum fun T _ => Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ inter_subset_right))

theorem balance (sep : Net.RectSep) (tiling : Sweep.Tiling gx gy Q S P F)
    (fit : ∀ i ∈ O, (R i).within Q)
    (light : ∀ T ∈ F, 2 * (O.filter fun i => (R i).meets T).card ≤ O.card) :
    ∃ D ⊆ F, D.card ≤ 512 * (F.card.sqrt + 1) ∧
      ∀ C : Ids, (∀ i ∈ C, (R i).within Q ∧ Survives D (R i)) →
        Net.Connected (fun i j => (R i).meets (R j)) C → 2 * (C ∩ O).card ≤ O.card := by
  have choices : ∀ i, ∃ T, i ∈ O → T ∈ F ∧ (R i).meets T := by
    intro i
    by_cases hi : i ∈ O
    · obtain ⟨T,ht,meet⟩ := tiling.dense _ (fit i hi)
      exact ⟨T,fun _ => ⟨ht,meet⟩⟩
    exact ⟨Q,fun h => (hi h).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp choices
  obtain ⟨D,sub,small,bal⟩ := separate sep tiling.pieces tiling.grid (votes O f)
    (fun _ _ => Nat.cast_nonneg _)
  refine ⟨D,sub,small,?_⟩
  intro C safe conn
  by_cases touch : ∃ T ∈ D, T ∈ incident F R C
  · obtain ⟨T,ht,h⟩ := touch
    have live := contained (fun i hi => (safe i hi).2) conn ht h
    have inc : C ∩ O ⊆ O.filter (fun i => (R i).meets T) := by
      intro i hi
      obtain ⟨hc,ho⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨ho,live i hc⟩
    exact (Nat.mul_le_mul_left 2 (card_le_card inc)).trans (light T (sub ht))
  have inc : incident F R C ⊆ F \ D := by
    intro T ht
    exact mem_sdiff.mpr ⟨(mem_filter.mp ht).1,fun h => touch ⟨T,h,ht⟩⟩
  have connected := incident_joined (F := F) tiling.dense (fun i hi => (safe i hi).1) conn
  have bound := bal _ inc connected
  rw [total (fun i hi => (hf i hi).1)] at bound
  have val := (mul_le_mul_of_nonneg_left (tally hf C) (by norm_num : (0:ℝ) ≤ 2)).trans bound
  exact_mod_cast val

end Short.Tile
