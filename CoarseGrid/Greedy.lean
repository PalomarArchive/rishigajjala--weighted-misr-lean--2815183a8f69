module

public import Global.Bounds

@[expose] public section

/-!
# Finite weighted anchor selection

Coalesce equal coordinates by testing the inclusive prefix mass. Whenever
the threshold is reached, choose the first such coordinate and remove
the entire prefix. The same construction with unit weights selects the
cuts of an internal band.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild

variable {α : Type} {x w : α → ℝ} {c : ℝ} {U : Finset α}

def eligible (x w : α → ℝ) (c : ℝ) (U : Finset α) : Finset ℝ :=
  (U.image x).filter (fun z => c ≤ ∑ i ∈ U with x i ≤ z, w i)

def chooseMass (x w : α → ℝ) (c : ℝ) : ℕ → Finset α → Finset ℝ
  | 0, _ => ∅
  | n+1, U =>
    let E := eligible x w c U
    if h : E.Nonempty then
      let z := E.min' h
      insert z (chooseMass x w c n (U.filter (fun i => z < x i)))
    else ∅

def pick (x w : α → ℝ) (c : ℝ) (U : Finset α) :=
  chooseMass x w c U.card U

structure Accurate (x w : α → ℝ) (c : ℝ) (U : Finset α) (A : Finset ℝ) : Prop where
  sub : A ⊆ U.image x
  count : (A.card : ℝ) * c ≤ ∑ i ∈ U, w i
  gap : ∀ J : Span, ¬ Stab A J → (∑ i ∈ U with J.hit (x i), w i) < c

lemma eligible_of_mass {V : Finset α} (hc : 0 < c) (hw : ∀ i ∈ U, 0 ≤ w i)
    (sub : V ⊆ U) (rich : c ≤ ∑ i ∈ V, w i) :
    ∃ i ∈ V, x i ∈ eligible x w c U := by
  have ne : V.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at rich
    exact hc.not_ge rich
  obtain ⟨i,hi,m⟩ := exists_max_image V x ne
  refine ⟨i,hi,mem_filter.mpr ⟨mem_image_of_mem _ (sub hi),rich.trans ?_⟩⟩
  exact sum_le_sum_of_subset_of_nonneg (fun j h => mem_filter.mpr ⟨sub h,m _ h⟩)
    (fun i hi _ => hw i (mem_filter.mp hi).1)

lemma chooseMass_accurate (hc : 0 < c) (n : ℕ) (hw : ∀ i ∈ U, 0 ≤ w i)
    (hn : U.card ≤ n) : Accurate x w c U (chooseMass x w c n U) := by
  induction n generalizing U with
  | zero =>
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst U
    constructor <;> simp [chooseMass,hc]
  | succ n ih =>
    by_cases e : (eligible x w c U).Nonempty
    · let z := (eligible x w c U).min' e
      let V := U.filter (fun i => z < x i)
      let A := chooseMass x w c n V
      have mz : z ∈ eligible x w c U := min'_mem _ _
      obtain ⟨a,b⟩ := mem_filter.mp mz
      have vsub : V ⊆ U := filter_subset _ _
      have small : V.card < U.card := by
        apply card_lt_card
        refine ⟨vsub,?_⟩
        intro rev
        obtain ⟨i,m,eq⟩ := mem_image.mp a
        exact (mem_filter.mp (rev m)).2.ne eq.symm
      have cert : Accurate x w c V A := ih (fun _ m => hw _ (vsub m)) (by omega)
      rw [chooseMass]
      dsimp only
      rw [dite_eq_left e]
      change Accurate x w c U (insert z A)
      constructor
      · exact insert_subset a (cert.sub.trans (image_mono x vsub))
      · have total : (∑ i ∈ U with x i ≤ z, w i) + (∑ i ∈ V, w i) =
            ∑ i ∈ U, w i := by
          simpa [V] using sum_filter_add_sum_filter_not U (fun i => x i ≤ z) w
        have num : ((insert z A).card : ℝ) ≤ A.card + (1:ℝ) := by
          exact_mod_cast card_insert_le z A
        exact (mul_le_mul_of_nonneg_right num hc.le).trans (by
          linarith only [b,cert.count,total])
      · intro J clear
        have no : ¬ J.hit z := fun h => clear ⟨_,mem_insert_self _ _,h⟩
        rcases no_hit_side no with left|right
        · apply lt_of_not_ge
          intro rich
          obtain ⟨i,mi,g⟩ := eligible_of_mass hc hw (filter_subset _ _) rich
          have min : z ≤ x i := min'_le _ _ g
          exact ((mem_filter.mp mi).2.2.trans_le left).not_ge min
        · have eq : (U.filter fun i => J.hit (x i)) = V.filter (fun i => J.hit (x i)) := by
            ext i
            simp only [V,mem_filter]
            exact ⟨fun h => ⟨⟨h.1,right.trans_lt h.2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
          rw [eq]
          exact cert.gap _ (fun ⟨_,m,h⟩ => clear ⟨_,mem_insert_of_mem m,h⟩)
    · rw [chooseMass]
      dsimp only
      rw [dite_eq_right e]
      refine ⟨empty_subset _,?_,?_⟩
      · simp only [card_empty,Nat.cast_zero,zero_mul]
        exact sum_nonneg hw
      · intro J _
        apply lt_of_not_ge
        intro rich
        obtain ⟨i,_,m⟩ := eligible_of_mass hc hw (filter_subset _ _) rich
        exact e ⟨x i,m⟩

lemma pick_accurate (hc : 0 < c) (hw : ∀ i ∈ U, 0 ≤ w i) :
    Accurate x w c U (pick x w c U) :=
  chooseMass_accurate hc _ hw le_rfl

lemma pick_nonempty (hc : 0 < c) (hw : ∀ i ∈ U, 0 ≤ w i)
    (sum : c ≤ ∑ i ∈ U, w i) :
    (pick x w c U).Nonempty := by
  obtain ⟨i,m,e⟩ := eligible_of_mass (x := x) hc hw (Subset.refl _) sum
  have ne : (eligible x w c U).Nonempty := ⟨x i,e⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ⟨i,m⟩).ne'
  unfold pick
  rw [hn,chooseMass]
  dsimp only
  rw [dite_eq_left ne]
  exact insert_nonempty _ _

end GridMW.CoarseBuild
