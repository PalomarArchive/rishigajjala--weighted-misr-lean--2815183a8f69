module

public import Global.Join

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

lemma start_empty (h : A.Valid) (V : Bellman A B v) (hj : j ≤ A.scale.D)
    (c : Call A B F j r Q ∅) : ∃ R, Score A B F v j r Q ∅ R := by
  refine ⟨⟨∅,∅,∅⟩,Subset.refl _,Subset.refl _,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp [counts]
  · simp [Board.W]
  · simpa [Board.W,bill,expense] using
      (mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) r) h.scales.gp.le)
        (A.valid_mass h Q))
  · simpa [Board.W] using V.nn _ hj _ c.grid c.sub

lemma call_skip (c : Call A B F (j+1) r Q U) (e : ¬ (B.current (j+1) U).Nonempty) :
    Call A B F j r Q U := by
  refine ⟨c.grid,c.sub,c.labels,c.fit,?_,c.steps⟩
  intro i hi
  have u : i ∈ B.later (j+1) U := mem_filter.mpr ⟨hi,fun he =>
    e ⟨i,mem_filter.mpr ⟨hi,he⟩⟩⟩
  exact c.later u

lemma Score.skip {R : Trace} (s : Score A B F v j r Q U R) (h : A.Valid)
    (p : A.Packing F A.outer) (V : Bellman A B v) (c : Call A B F (j+1) r Q U)
    (hj : j+1 ≤ A.scale.D) : Score A B F v (j+1) r Q U R := by
  refine ⟨s.kept,s.lost,s.cover,s.geometry,?_,?_,s.cap,
    s.value.trans (V.skip (j+1) (Nat.succ_pos _) hj _ c.grid c.sub)⟩
  · intro x y
    refine (s.depth x y).trans ?_
    simp only [limit,Nat.succ_mul]
    omega
  · refine s.direct.trans (mul_le_mul_of_nonneg_right ?_ (h.profit (c.packing p).sub))
    unfold effort
    have := h.scales.lp
    gcongr
    exact Nat.le_succ _

lemma branchStep (h : A.Valid) (b : B.Valid A) (p : A.Packing F A.outer)
    (V : Bellman A B v) (small : PartitionTheorem) (big : BigTheorem)
    (c : Call A B F (j+1) r Q U) (hj : j+1 ≤ A.scale.D)
    (ne : (B.current (j+1) U).Nonempty) : ∃ M, Step A B F v (j+1) r Q U M := by
  by_cases sm : Small A B (j+1) Q
  · exact smallStep h b p V small c hj ne sm
  cases r with
  | zero =>
    have h0 := card_pos.mpr (ne.mono (filter_subset _ _))
    have h1 := c.steps
    rw [pow_zero] at h1
    omega
  | succ r => exact largeStep h b p V big c hj ne sm

lemma trace_exists (h : A.Valid) (b : B.Valid A) (p : A.Packing F A.outer)
    (V : Bellman A B v) (small : PartitionTheorem) (big : BigTheorem)
    (c : Call A B F j r Q U) (hj : j ≤ A.scale.D) :
    ∃ R, Score A B F v j r Q U R := by
  induction n : j+r using Nat.strong_induction_on generalizing j r U Q with
  | ind n ih =>
    by_cases ne : U.Nonempty
    · have pj := c.positive ne
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pj.ne'
      by_cases current : (B.current (l+1) U).Nonempty
      · obtain ⟨M,s⟩ := branchStep h b p V small big c hj current
        have each (P : Box) : ∃ R, P ∈ M.children →
            Score A B F v M.stage M.turns P (A.slice M.pending P) R := by
          by_cases hp : P ∈ M.children
          · obtain ⟨R,f⟩ := ih _ (s.decrease.trans_eq n) (s.calls _ hp) (s.stage.trans hj) rfl
            exact ⟨R,fun _ => f⟩
          · exact ⟨⟨∅,∅,∅⟩,fun hp' => (hp hp').elim⟩
        exact ⟨_,s.join (T := fun P => (each P).choose)
          (fun P hp => (each P).choose_spec hp) h (c.packing p).sub⟩
      · obtain ⟨R,g⟩ := ih (l+r) (by omega) (call_skip c current) (by omega) rfl
        exact ⟨R,g.skip h p V c hj⟩
    · rw [not_nonempty_iff_eq_empty.mp ne] at c ⊢
      exact start_empty h V hj c

lemma full_trace (h : A.Valid) (b : B.Valid A) (p : A.Packing F A.outer)
    (V : Bellman A B v) (small : PartitionTheorem) (big : BigTheorem)
    (pending : ∀ i ∈ F, 0 < B.tag i) :
    ∃ R, Score A B F v A.scale.D A.scale.D A.outer F R := by
  apply trace_exists h b p V small big _ le_rfl
  refine ⟨h.enclosing,brefl _,Subset.refl _,p.fit,
    fun i hi => ⟨pending i hi,b.range _ (p.sub hi)⟩,?_⟩
  have a := card_le_card p.sub
  have d : (2:ℕ)^(A.scale.D-4) ≤ 2^A.scale.D := Nat.pow_le_pow_right
    (by decide) (Nat.sub_le _ _)
  have e := h.scales.room
  omega

end GridMW
