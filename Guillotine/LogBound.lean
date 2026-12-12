module

public import Guillotine.LogHeight
public import Guillotine.Strict
public import Guillotine.Closed

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

/-- From the tower inequality to the ratio with an explicit logarithm.
Positivity of the guillotine optimum follows from the same inequality. -/
theorem logStarCertified : LogStarBound best := by
  obtain ⟨C,hC,rate⟩ := ratioCertified
  obtain ⟨D,hD,col⟩ := partition
  let M := max C D
  have b (S : Finset Rect) (w : Rect → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a)
      (P : Finset Rect) (u : P ⊆ S) (p : Packing P) (t : ℕ) (h : P.card ≤ tower t) :
      value w P ≤ (↑(M*(1+t)) : ℝ) * guillOpt S w := by
    rw [← value_best,Nat.add_comm 1]
    obtain ⟨sub,_,r⟩ := rate t S w hw
    exact (r P u p h).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (sum_nonneg fun _ m => hw _ (sub m)))
  have upper (S : Finset Rect) (w : Rect → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a)
      (hp : 0 < opt S w) :
      0 < guillOpt S w ∧ opt S w / guillOpt S w ≤ ↑(M * (1 + logStar S.card)) := by
    have bound : opt S w ≤ (↑(M * (1 + logStar S.card)) : ℝ) * guillOpt S w := by
      apply sup'_le
      intro P v
      have m : P ⊆ S ∧ Packing P := by
        rcases mem_insert.mp v with rfl|a
        · exact ⟨empty_subset _,by simp [Packing]⟩
        · exact ⟨mem_powerset.mp (mem_filter.mp a).1,(mem_filter.mp a).2⟩
      exact b S w hw P m.1 m.2 _ ((card_le_card m.1).trans (height_logStar _).1)
    have pos : 0 < guillOpt S w := pos_of_mul_pos_right (hp.trans_le bound) (Nat.cast_nonneg _)
    exact ⟨pos,(div_le_iff₀ pos).mpr bound⟩
  refine ⟨fun S w => ⟨(best_exact S w).1,(best_exact S w).2.1,value_best S w⟩,
    ⟨M,lt_of_lt_of_le hC (le_max_left _ _),?_,?_,upper⟩,?_⟩
  · intro S p
    obtain ⟨f,g⟩ := col _ S p (height_logStar S.card).1
    have bound : D*(logStar S.card + 1) ≤ M*(1+logStar S.card) := by
      rw [Nat.add_comm 1]
      exact Nat.mul_le_mul_right _ (le_max_right _ _)
    refine ⟨fun a => Fin.castLE bound (f a),?_⟩
    intro i
    by_cases h : ∃ j, Fin.castLE bound j = i
    · obtain ⟨j,rfl⟩ := h
      refine (g j).sub (fun a ha => ?_)
      obtain ⟨m,e⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨m,Fin.ext (congrArg (fun z : Fin (M*(1+logStar S.card)) => z.val) e)⟩
    · rw [filter_false_of_mem (fun a _ e => h ⟨f a,e⟩)]
      exact Sep.empty
  · exact fun S w hw P u p => b S w hw P u p _ (height_logStar P.card).1
  · intro n hn
    obtain ⟨t,S,h,p,cl,grid,c,_,g,low⟩ := strictOptimalLoss n hn
    have e : opt S (fun _ => 1) = n := (opt_one p).trans (congrArg Nat.cast c)
    have pos := (upper S (fun _ => 1) (fun _ _ => zero_le_one)
      (e.symm ▸ Nat.cast_pos.mpr hn)).1
    refine ⟨S,c,cl,grid,e,pos,?_,?_⟩
    · apply (div_le_div_iff₀ (by norm_num) pos).mpr
      rw [← value_best,e,← h.eq,Nat.add_comm 1,mul_comm (n:ℝ)]
      simp only [value,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast g
    · rw [← h.eq,Nat.add_comm 1]
      exact low

theorem closedLogStar :
    ∃ C : ℕ, 0 < C ∧ ∀ s R w, (∀ i ∈ s, 0 ≤ w i) →
      closedBest s R w ∈ MWISR.packings s R ∧ ClosedSep R (closedBest s R w) ∧
      ∀ P ∈ MWISR.packings s R,
        (∑ i ∈ P, w i) ≤ (↑(C * (1 + logStar P.card)) : ℝ) * ∑ i ∈ closedBest s R w, w i := by
  obtain ⟨C,h,g⟩ := closedRatioCertified
  refine ⟨C,h,?_⟩
  intro s R w hw
  obtain ⟨u,v,k⟩ := g s R w hw
  refine ⟨u,v,?_⟩
  intro P p
  rw [Nat.add_comm 1]
  exact k P p _ (height_logStar P.card).1

end Guillotine
