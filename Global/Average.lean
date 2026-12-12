module

public import Global.Weights

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

lemma one_omission (T k : ℕ) : ((range T).filter fun r => (k+r)%T = 0).card ≤ 1 := by
  rw [card_le_one]
  have order (r u : ℕ) (hr : r < T) (hu : u < T)
      (ar : (k+r)%T = 0) (au : (k+u)%T = 0) : r ≤ u := by
    by_contra! lt
    have e := Nat.div_add_mod (k+r) T
    have f := Nat.div_add_mod (k+u) T
    have d : (k+u)/T < (k+r)/T := by
      by_contra! n
      have g := Nat.mul_le_mul_left T n
      omega
    have g := Nat.mul_le_mul_left T d
    rw [Nat.mul_succ] at g
    omega
  intro r hr u hu
  obtain ⟨h,e⟩ := mem_filter.mp hr
  obtain ⟨m,f⟩ := mem_filter.mp hu
  exact le_antisymm (order _ _ (mem_range.mp h) (mem_range.mp m) e f)
    (order _ _ (mem_range.mp m) (mem_range.mp h) f e)

def Board.omitSet (A : Board) (F : IDSet) (r : ℕ) :=
  F.filter fun i => (A.bucket i + r)%A.scale.T = 0

lemma Board.Valid.omissions (h : A.Valid) (sub : F ⊆ A.labels) :
    ∑ r ∈ range A.scale.T, A.W (A.omitSet F r) ≤ A.W F := by
  unfold Board.W Board.omitSet
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have e : (((range A.scale.T).filter fun r => (A.bucket i+r)%A.scale.T = 0).card : ℝ) ≤ 1 :=
    by exact_mod_cast (one_omission A.scale.T (A.bucket i))
  simpa only [one_mul,sum_filter] using sum_by_card (w := fun _ => A.w i)
    (fun _ _ => le_rfl) (h.nn sub i hi) e

lemma Board.Valid.lightTrial (h : A.Valid) (sub : F ⊆ A.labels) :
    ∃ r < A.scale.T, A.W (A.omitSet F r) ≤ A.scale.α * A.W F := by
  have bound : (∑ r ∈ range A.scale.T, A.W (A.omitSet F r)) ≤
      ∑ _r ∈ range A.scale.T, A.scale.α * A.W F := by
    refine (h.omissions sub).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc]
    exact le_mul_of_one_le_left (h.profit sub) h.scales.avg
  obtain ⟨r,hr,e⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr h.scales.trials.ne') bound
  exact ⟨r,mem_range.mp hr,e⟩

lemma Board.Valid.smallWeights (h : A.Valid) (sub : F ⊆ A.labels) :
    A.W (F.filter fun i => ¬ A.visible i) ≤ A.scale.α * A.best := by
  let V := F.filter fun i => ¬ A.visible i
  by_cases ne : A.labels.Nonempty
  · have ht := h.top_pos
    have a := h.scales.pos
    have pos : 0 < (A.labels.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
    have use : (A.labels.card : ℝ) * A.W V ≤ (A.labels.card : ℝ) * (A.scale.α*A.best) := by
      unfold Board.W
      rw [mul_sum]
      apply sum_by_card (w := fun i => (A.labels.card:ℝ) * A.w i) _ (by positivity)
        (fit_card ((filter_subset _ _).trans sub))
      exact fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
    exact le_of_mul_le_mul_left use pos
  · have emp : F = ∅ := eq_empty_of_forall_notMem fun i hi => ne ⟨i,sub hi⟩
    rw [emp]
    simpa [Board.W] using mul_nonneg h.scales.pos.le h.top_pos.le

def Board.retained (A : Board) (F : IDSet) (r : ℕ) := F.filter (A.selected r)

lemma Board.Valid.retainedWeight (h : A.Valid) (sub : F ⊆ A.labels)
    (top : A.best ≤ A.W F) :
    ∃ r < A.scale.T, (1-2*A.scale.α) * A.W F ≤ A.W (A.retained F r) := by
  obtain ⟨r,hr,le⟩ := h.lightTrial sub
  let K := A.retained F r
  let D := F.filter fun i => ¬A.visible i
  have all : F ⊆ K ∪ (A.omitSet F r ∪ D) := by
    intro i hi
    by_cases vis : A.visible i
    · by_cases o : (A.bucket i + r)%A.scale.T = 0
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,o⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,vis,o⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,vis⟩))
  have sk : K ⊆ A.labels := (filter_subset _ _).trans sub
  have so : A.omitSet F r ⊆ A.labels := (filter_subset _ _).trans sub
  have price : A.W F ≤ A.W K + (A.W (A.omitSet F r) + A.W D) := by
    refine (h.monoW (union_subset sk (union_subset so ((filter_subset _ _).trans sub))) all).trans ?_
    exact (sum_union_le_total (h.nn sk)).trans (add_le_add_right
      (sum_union_le_total (h.nn so)) _)
  have low : A.W D ≤ A.scale.α * A.W F :=
    (h.smallWeights sub).trans (mul_le_mul_of_nonneg_left top h.scales.pos.le)
  refine ⟨r,hr,?_⟩
  change _ ≤ A.W K
  linarith only [low,le,price]

end GridMW
