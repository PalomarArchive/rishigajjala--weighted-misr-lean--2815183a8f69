module

public import AxisParallelGuillotineCuts.Analysis.Transport
public import AxisParallelGuillotineCuts.Analysis.Iteration
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section
open Classical

theorem packing_subset {A B : Finset Box} (h : Packing B) (sub : A ⊆ B) : Packing A :=
  fun a ha b hb ne => h a (sub ha) b (sub hb) ne

/-- Restrict an optimal cutting tree to each of two constituent packets. -/
theorem g_union_le (A B : Finset Box) : g (A ∪ B) ≤ g A + g B := by
  obtain ⟨S, sub, tree, card⟩ := exists_optimum (A ∪ B)
  have piece (F : Finset Box) : (S ∩ F).card ≤ g F := by
    apply le_g Finset.inter_subset_right
    exact slicable_restrict tree (fun _ hx => (Finset.mem_inter.mp hx).1)
  have cover : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro a ha
    rcases Finset.mem_union.mp (sub ha) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,h⟩)
  rw [←card]
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (piece A) (piece B)))

private theorem exists_bound (S : Finset Box) (f : Box → ℝ) :
    ∃ b : ℝ, ∀ r ∈ S, f r ≤ b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max (f a) b, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact le_max_left ..
    · exact (hb r h).trans (le_max_right ..)

def shiftX (d : ℝ) : Box → Box := mapBox (OrderIso.addRight d) (OrderIso.refl ℝ)

private theorem shiftX_injective (d : ℝ) : Function.Injective (shiftX d) :=
  (orderBoxEquiv (OrderIso.addRight d) (OrderIso.refl ℝ)).injective

private theorem g_shiftX (d : ℝ) (S : Finset Box) : g (S.image (shiftX d)) = g S :=
  g_mapBox _ _ _

private theorem packing_shiftX {S : Finset Box} (hS : Packing S) (d : ℝ) :
    Packing (S.image (shiftX d)) := by
  intro x hx y hy ne
  obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hyb⟩ := Finset.mem_image.mp hy
  subst x
  subst y
  have h := hS a ha b hb (fun he => ne (congrArg (shiftX d) he))
  simpa only [DisjointBoxes,shiftX,mapBox,OrderIso.addRight_apply,OrderIso.refl_apply,
    add_lt_add_iff_right] using h

/-- Place a translated copy of B strictly to the right of A. -/
theorem append_packet {A B : Finset Box} (hA : Packing A) (hB : Packing B) :
    ∃ T : Finset Box, Packing T ∧ T.card = A.card + B.card ∧ g T ≤ g A + g B := by
  obtain ⟨u, hu⟩ := exists_bound A Rect.right
  obtain ⟨v, hv⟩ := exists_bound B (fun b => -b.left)
  let d := u+v+1
  let V := B.image (shiftX d)
  have cross : ∀ a ∈ A, ∀ b ∈ V, a.right < b.left := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    change a.right < x.left + (u+v+1)
    have ha' := hu a ha
    have hx' := hv x hx
    linarith
  have dis : Disjoint A V := Finset.disjoint_left.mpr (fun a ha hb =>
    (lt_asymm (cross a ha a hb)) a.width_pos)
  have hp : Packing (A ∪ V) := by
    intro a ha b hb ne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hA _ ha _ hb ne
    · exact Or.inl (cross a ha b hb)
    · exact Or.inr (Or.inl (cross b hb a ha))
    · exact packing_shiftX hB d _ ha _ hb ne
  refine ⟨A ∪ V, hp, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (shiftX_injective d)]
  · simpa only [V, g_shiftX] using g_union_le A V

/-- An arbitrary number of horizontally separated copies. -/
theorem repeat_packet {F : Finset Box} (hF : Packing F) (j : ℕ) :
    ∃ T : Finset Box, Packing T ∧ T.card = j * F.card ∧ g T ≤ j * g F := by
  induction j with
  | zero => exact ⟨∅, by simp [Packing], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨A, hA, ca, ga⟩ := ih
    obtain ⟨T, hT, ct, gt⟩ := append_packet hA hF
    exact ⟨T, hT, by rw [ct, ca, Nat.succ_mul],
      by simpa only [Nat.succ_mul] using gt.trans (Nat.add_le_add_right ga _)⟩

/-- Pad to exactly n boxes using full translated packets and a restriction. -/
theorem geometric_padding {F : Finset Box} (hF : Packing F) (pos : 0 < F.card)
    (n : ℕ) (_hn : F.card ≤ n) :
    ∃ T : Finset Box, Packing T ∧ T.card = n ∧ g T ≤ (n/F.card + 1) * g F := by
  obtain ⟨A, hA, ca, ga⟩ := repeat_packet hF (n/F.card+1)
  have hcount : n ≤ A.card := by
    rw [ca, Nat.add_mul, Nat.one_mul]
    have hm := Nat.mod_lt n pos
    have hd := Nat.div_add_mod n F.card
    rw [Nat.mul_comm F.card] at hd
    omega
  obtain ⟨T, sub, ct⟩ := Finset.exists_subset_card_eq hcount
  exact ⟨T, packing_subset hA sub, ct, (g_mono sub).trans ga⟩

theorem singleton_packing (q : Box) : Packing {q} := by
  intro a ha b hb ne
  simp only [Finset.mem_singleton] at ha hb
  exact (ne (ha.trans hb.symm)).elim

@[simp] theorem g_singleton (q : Box) : g {q} = 1 := by
  apply Nat.le_antisymm (by simpa using g_le_card {q})
  have tree : Slicable (fun r => r ∈ ({q} : Finset Box)) := by
    apply Slicable.leaf
    intro a b ha hb
    simp only [Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  simpa only [Finset.card_singleton] using le_g (Finset.Subset.refl {q}) tree

/-- The initial one-rectangle packing for the iteration. -/
theorem singleton_seed :
    ∃ F : Finset Box, Packing F ∧ F.card = 1 ∧ g F = 1 := by
  let q : Box := ⟨0,1,0,1,by norm_num,by norm_num⟩
  exact ⟨{q}, singleton_packing q, by simp, by simp⟩

/- This copy omits the concluding natural-logarithm corollary.
The binary-tower statement uses Iteration.iteration_and_padding directly
in Guillotine.Sharp. -/

end
end AxisParallelGuillotineCuts.Guillotine
