module

public import AxisParallelGuillotineCuts.Analysis.Assembly
public import AxisParallelGuillotineCuts.Analysis.StaircaseHits

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine.Staircase
noncomputable section
open Classical Finset

/-- Scales whose cut charges apply to this packet of a selected family. -/
abbrev hostHits (S : Finset Box) (N C k : ℕ) (s : Site N) : Finset (Fin k) :=
  hitLevels (fun r => r ∈ S) N C k s.1 s.2

/-- Each represented band contributes at most k actual blue rectangles. -/
theorem selected_blues_card (N k : ℕ) (S : Finset Box) :
    (S ∩ blues N k).card ≤ k * (activeBands (fun r => r ∈ S) N k).card := by
  let A := activeBands (fun r => r ∈ S) N k
  let J := A ×ˢ (univ : Finset (Fin k))
  have cover : S ∩ blues N k ⊆ J.image blueAt := by
    intro r hr
    obtain ⟨hs,hb⟩ := mem_inter.mp hr
    obtain ⟨v, _, h⟩ := mem_image.mp hb
    have hv : v.1 ∈ A := by
      simp only [A, activeBands, mem_filter, mem_univ, true_and]
      refine ⟨v.2, ?_⟩
      change blueAt v ∈ S
      rw [h]
      exact hs
    exact mem_image.mpr ⟨v, mem_product.mpr ⟨hv,mem_univ _⟩, h⟩
  calc
    _ ≤ (J.image blueAt).card := card_le_card cover
    _ ≤ J.card := card_image_le
    _ = _ := by simp [J,A,Nat.mul_comm]

/-- Every selected rectangle belongs to a selected packet or a represented band. -/
theorem selected_card_budget {N k : ℕ} (copies : Site N → Finset Box)
    (S : Finset Box) (sub : S ⊆ assembled k copies) :
    S.card ≤ (∑ i, (S ∩ copies i).card) + k*(activeBands (fun r => r ∈ S) N k).card := by
  let P := univ.biUnion (fun i => S ∩ copies i)
  have cover : S ⊆ P ∪ (S ∩ blues N k) := by
    intro r hr
    rcases mem_union.mp (sub hr) with p | b
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp p
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hr,hi⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hr,b⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add card_biUnion_le (selected_blues_card N k S)))

/-- The host-indexed double count in the same index type as the placed packets. -/
theorem actual_blue_density_by_site (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C)
    (S : Finset Box) (tree : Slicable (fun r => r ∈ S)) :
    k * (activeBands (fun r => r ∈ S) (C^k) k).card ≤
      (∑ i : Site (C^k), (hostHits S (C^k) C k i).card) + k*(8*C^(k-1)) := by
  simpa only [hostHits, Site, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib] using actual_blue_density_by_host tree C k evenC hC

/-- Sum the placed-copy loss certificates, and use the forced hits to pay for
the selected blue rectangles across all represented bands. -/
theorem assembled_selected_bound (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C)
    (copies : Site (C^k) → Finset Box) (S : Finset Box) (sub : S ⊆ assembled k copies)
    (tree : Slicable (fun r => r ∈ S))
    (cost : ∀ i, (S ∩ copies i).card + (hostHits S (C^k) C k i).card ≤ k) :
    S.card ≤ 2 * (C^k) * k + 8*k*C^(k-1) := by
  have budget := selected_card_budget copies S sub
  have hits := actual_blue_density_by_site C k evenC hC S tree
  have total := sum_le_sum (s := univ) (fun i _ => cost i)
  rw [sum_add_distrib] at total
  have slots : (∑ _i : Site (C^k), k) = 2 * (C^k) * k := by simp [Site]
  rw [slots] at total
  have order : k*(8*C^(k-1)) = 8*k*C^(k-1) := by ring
  omega

end
end AxisParallelGuillotineCuts.Guillotine.Staircase
