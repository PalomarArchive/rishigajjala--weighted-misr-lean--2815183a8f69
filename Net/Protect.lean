module

public import Net.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Keeping an independent set intact

Each ordinary vertex pays its own weight and a copy of it to certain
earlier vertices. This permits restoring a deleted protected vertex at the
expense of its later neighbors. There is no bound on its degree.
-/
open Classical Finset
noncomputable section
namespace Net

variable {S U P C : Finset ℕ} {E H F : Graph} {o : OrderKey}
  {r j : ℕ → ℕ} {t k q : ℕ}

private theorem connected_old (symm : ∀ ⦃i j⦄, E i j → E j i)
    (ind : Independent E (U \ S))
    (edge : ∀ i ∈ U, ∀ j ∈ U, E i j → F i j)
    (short : ∀ x ∈ U \ S, ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S,
      E x y → E x z → y ≠ z → F y z)
    (sub : C ⊆ U) (conn : Connected E C) : Connected F (C ∩ S) := by
  intro f hf i hi j hj
  let g (v : ℕ) : Prop :=
    if v ∈ S then f v else ∃ u ∈ C ∩ S, E v u ∧ f u
  have old : ∀ v ∈ C ∩ S, g v ↔ f v :=
    fun v hv => (ite_eq_left (mem_inter.mp hv).2).to_iff
  have ins : C ∩ S ⊆ U ∩ S :=
    fun _ h => mem_inter.mpr ⟨sub (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have next : ∀ v ∈ U \ S, ∀ u ∈ C ∩ S, E v u → (g v ↔ g u) := by
    intro v hv u hu e
    rw [old u hu]
    simp only [g,ite_eq_right (mem_sdiff.mp hv).2]
    constructor
    · rintro ⟨x,hx,evx,hfx⟩
      by_cases he : x = u
      · exact he ▸ hfx
      exact (hf x hx u hu (short v hv x (ins hx) u (ins hu) evx e he)).mp hfx
    · exact fun hfu => ⟨u,hu,e,hfu⟩
  have cg : ∀ v ∈ C, ∀ u ∈ C, E v u → (g v ↔ g u) := by
    intro v hv u hu e
    by_cases hvs : v ∈ S
    · have hv' := mem_inter.mpr ⟨hv,hvs⟩
      by_cases hus : u ∈ S
      · have hu' := mem_inter.mpr ⟨hu,hus⟩
        exact (old v hv').trans ((hf v hv' u hu'
          (edge v (sub hv) u (sub hu) e)).trans (old u hu').symm)
      exact (next u (mem_sdiff.mpr ⟨sub hu,hus⟩) v hv' (symm e)).symm
    have hv' : v ∈ U \ S := mem_sdiff.mpr ⟨sub hv,hvs⟩
    by_cases hus : u ∈ S
    · exact next v hv' u (mem_inter.mpr ⟨hu,hus⟩) e
    by_cases he : v = u
    · rw [he]
    exact (ind v hv' u (mem_sdiff.mpr ⟨sub hu,hus⟩) he e).elim
  exact (old i hi).symm.trans ((conn g cg i (mem_inter.mp hi).1
    j (mem_inter.mp hj).1).trans (old j hj))

/-- It suffices to complete the surviving neighborhood of each new
vertex to a clique in the graph on which the old ranking was made. -/
theorem Ranking.restore (hr : Ranking F S r t)
    (symm : ∀ ⦃i j⦄, E i j → E j i)
    (ind : Independent E (U \ S))
    (edge : ∀ i ∈ U, ∀ j ∈ U, E i j → F i j)
    (short : ∀ x ∈ U \ S, ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S,
      E x y → E x z → y ≠ z → F y z) :
    Ranking E U (fun v => if v ∈ S then r v else t) (t+1) := by
  constructor
  · intro v _
    dsimp only
    split
    · exact (hr.1 v ‹_›).trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  intro C hc hn conn
  by_cases hcs : (C ∩ S).Nonempty
  · have small : C ∩ S ⊆ S := inter_subset_right
    obtain ⟨x,hx,hm⟩ := hr.2 _ small hcs (connected_old symm ind edge short hc conn)
    refine ⟨x,(mem_inter.mp hx).1,?_⟩
    intro u hu hne
    simp only [ite_eq_left (small hx)]
    split
    · exact hm u (mem_inter.mpr ⟨hu,‹_›⟩) hne
    exact hr.1 x (small hx)
  have hs : C ⊆ U \ S := fun x hx =>
    mem_sdiff.mpr ⟨hc hx,fun h => hcs ⟨x,mem_inter.mpr ⟨hx,h⟩⟩⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨x,hx,?_⟩
  intro u hu hne
  obtain ⟨z,hz,hxz,exz⟩ := conn.exists_neighbor symm hx hu hne.symm
  exact (ind x (hs hx) z (hs hz) hxz exz).elim

section Weights

def charge (U : Finset ℕ) (K : ℕ → Finset ℕ) (w : ℕ → ℝ) (v : ℕ) :=
  ∑ i ∈ U, if v ∈ K i then w i else 0

def charged (U : Finset ℕ) (K : ℕ → Finset ℕ) (Y : Finset ℕ) :=
  U.filter fun i => ∃ v ∈ Y, v ∈ K i

theorem charge_nonneg {w : ℕ → ℝ} (hw : ∀ i ∈ U, 0 ≤ w i)
    (K : ℕ → Finset ℕ) (v : ℕ) : 0 ≤ charge U K w v :=
  sum_nonneg fun i hi => by split <;> [exact hw i hi; exact le_rfl]

theorem charge_total {w : ℕ → ℝ} (hw : ∀ i ∈ U, 0 ≤ w i)
    {K : ℕ → Finset ℕ} (hk : ∀ i ∈ U, (K i).card ≤ k) (S : Finset ℕ) :
    (∑ v ∈ S, charge U K w v) ≤ (k : ℝ) * ∑ i ∈ U, w i := by
  unfold charge
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hw i hi)
  exact (card_le_card (show (S.filter (· ∈ K i)) ⊆ K i from
    fun _ h => (mem_filter.mp h).2)).trans (hk i hi)

theorem charged_cost {w : ℕ → ℝ} (hw : ∀ i ∈ U, 0 ≤ w i)
    (K : ℕ → Finset ℕ) (Y : Finset ℕ) :
    (∑ i ∈ charged U K Y, w i) ≤ ∑ v ∈ Y, charge U K w v := by
  unfold charge
  rw [sum_comm]
  let f (i : ℕ) := ∑ v ∈ Y, if v ∈ K i then w i else 0
  have pos : ∀ i ∈ U, ∀ v ∈ Y, 0 ≤ if v ∈ K i then w i else 0 := by
    intro i hi v _
    split <;> [exact hw i hi; exact le_rfl]
  apply le_trans _ (sum_mono_on (w := f) (fun i hi => sum_nonneg (pos i hi))
    (show charged U K Y ⊆ U from filter_subset _ _))
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',v,hv,hvk⟩ := mem_filter.mp hi
  simpa only [ite_eq_left hvk] using single_le_sum (pos i hi') hv

end Weights

end Net
