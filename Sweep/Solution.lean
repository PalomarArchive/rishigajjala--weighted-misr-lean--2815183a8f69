module

public import Sweep.Round
public import Sweep.Fill

@[expose] public section

/-! Rectangular tiling theorem with explicit constant 4 * 8^d. -/
noncomputable section
open Classical Finset CutCount Bands
namespace Sweep

variable {gx gy : Finset ℝ} {Q : Box} {S A : Finset Box} {d : ℕ} {rank : Span → ℕ}

lemma protected_board (job : OpenTask gx gy Q S A) (lam : Laminar d rank A) :
    ∃ F, Board gx gy Q F ∧ S ⊆ F ∧ (∀ R ∈ A, ∃ T ∈ F, R.within T) ∧
      F.card + 1 ≤ 8^d*(S.card+1) := by
  induction d generalizing S A with
  | zero =>
    refine ⟨S,job.board,Subset.refl _,?_,by simp⟩
    intro R r
    obtain ⟨p,h⟩ := lam.levels _ r
    omega
  | succ d ih =>
    obtain ⟨C,a⟩ := one_round job lam
    obtain ⟨F,b,sub,cover,count⟩ := ih (a.next job) (a.lower lam)
    refine ⟨F,b,fun _ e => sub (mem_union_left _ e),?_,?_⟩
    · intro R r
      rcases a.classify r with m|⟨T,t,w⟩
      · exact cover R m
      · exact ⟨T,sub (mem_union_right _ t),w⟩
    · have bound : (S ∪ C).card + 1 ≤ 8*(S.card+1) := by
        have h := card_union_le S C
        have c := a.count
        omega
      rw [pow_succ,Nat.mul_assoc]
      exact count.trans (Nat.mul_le_mul_left _ bound)

theorem sweepBound (d : ℕ) (gx gy : Finset ℝ) (Q : Box) (S P : Finset Box)
    (rank : Span → ℕ) (board : OnGrid gx gy Q) (grid : ∀ R ∈ S ∪ P, OnGrid gx gy R)
    (pcs : Pieces Q (S ∪ P)) (sep : Disjoint S P) (lam : Laminar d rank P) :
    ∃ F : Finset Box, Tiling gx gy Q S P F ∧ F.card ≤ 4*8^d*(S.card+1) := by
  obtain ⟨F,b,sub,cover,count⟩ := protected_board (task_start board grid pcs sep) lam
  refine ⟨completion gx gy Q F,⟨b.complete.pieces,b.complete.grid,
    fun _ e => mem_union_left _ (sub e),?_,fun _ f => b.dense f⟩,?_⟩
  · intro R r
    obtain ⟨T,t,h⟩ := cover R r
    exact ⟨T,mem_union_left _ t,h⟩
  · rw [Nat.mul_assoc]
    exact b.bound.trans ((show 4*F.card+1 ≤ 4*(F.card+1) by omega).trans
      (Nat.mul_le_mul_left 4 count))

theorem sweepTheorem : SweepTheorem :=
  fun d => ⟨4*8^d,by change 0 < 4*8^d; positivity,sweepBound d⟩

end Sweep
