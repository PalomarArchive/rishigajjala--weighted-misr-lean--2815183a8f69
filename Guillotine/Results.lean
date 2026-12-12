module

public import Guillotine.Tower
public import GuillotineStatement
public import Guillotine.DP
public import Guillotine.Sharp

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

/-- Choose a color only once, prior to the choice of weights. -/
theorem partition : PartitionTheorem := by
  obtain ⟨C,h,g⟩ := coloring
  refine ⟨C,h,?_⟩
  intro t S p hS
  obtain ⟨parts,all,cover⟩ := g t S p hS
  let color : Rect → Fin (C*(t+1)) := fun a =>
    if m : a ∈ S then (cover a m).choose else ⟨0,Nat.mul_pos h (by omega)⟩
  refine ⟨color,fun i => (all i).2.sub ?_⟩
  intro a ha
  obtain ⟨m,e⟩ := mem_filter.mp ha
  rw [← e]
  simpa only [color,dite_eq_left m] using (cover a m).choose_spec

/-- Take a heaviest class in the partition. -/
theorem weighted : WeightTheorem := by
  obtain ⟨C,h,g⟩ := partition
  refine ⟨C,h,?_⟩
  intro t S p hS w _
  obtain ⟨color,sep⟩ := g t S p hS
  let f (i : Fin (C*(t+1))) := ∑ a ∈ S with color a = i, w a
  obtain ⟨i,_,mx⟩ := exists_max_image univ f
    ⟨⟨0,Nat.mul_pos h (by omega)⟩,mem_univ _⟩
  refine ⟨_,filter_subset _ _,sep i,?_⟩
  calc
    (∑ a ∈ S, w a) = ∑ j, f j := (sum_fiberwise S color w).symm
    _ ≤ univ.card • f i := sum_le_card_nsmul univ f (f i) mx
    _ = _ := by rw [card_fin,nsmul_eq_mul]

theorem ratioCertified : GuillRatio best := bestRatio weighted

theorem height_exists (n : ℕ) : ∃ t, Height n t := by
  have p : ∃ k, n ≤ tower k := by
    refine ⟨n,?_⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (Nat.lt_two_pow_self)
  exact ⟨Nat.find p,Nat.find_spec p,fun j lt => Nat.lt_of_not_ge (Nat.find_min p lt)⟩

/-- A single family witnesses all three losses at each positive size. -/
theorem optimalLoss : TightExample best := by
  intro n hn
  obtain ⟨t,hh⟩ := height_exists n
  obtain ⟨S,p,c,b⟩ := sharpAtSize n hn
  have bb : ∀ T ⊆ S, Sep T → (t+1)*T.card ≤ 16*n := by
    intro T sub sep
    cases t with
    | zero =>
      have := (card_le_card sub).trans_eq c
      rw [zero_add,one_mul]
      omega
    | succ j => exact b T sub sep j (hh.2 j (by omega))
  obtain ⟨u,e,_⟩ := best_exact S (fun _ => 1)
  refine ⟨t,S,hh,p,c,bb,bb _ u e,?_⟩
  rintro k ⟨parts,hparts,hcover⟩
  have cover : S ⊆ univ.biUnion parts := by
    intro A hA
    obtain ⟨i,hi⟩ := hcover A hA
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have total : n ≤ ∑ i, (parts i).card := c ▸ (card_le_card cover).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    (t+1)*n ≤ (t+1) * ∑ i, (parts i).card := Nat.mul_le_mul_left _ total
    _ = ∑ i, (t+1)*(parts i).card := mul_sum ..
    _ ≤ ∑ _i : Fin k, 16*n :=
      sum_le_sum fun i _ => bb _ (hparts i).1 (hparts i).2
    _ = 16*k*n := by simp [Nat.mul_left_comm, Nat.mul_assoc]

end Guillotine
