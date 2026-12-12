module

public import AxisParallelGuillotineCuts.Analysis.Geometry.Staircase
public import AxisParallelGuillotineCuts.Analysis.Knots

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine.Staircase
open AxisParallelGuillotineCuts.Guillotine
noncomputable section

def near (C j : ℕ) : ℝ := (C^j : ℕ)
def far (C j : ℕ) : ℝ := (3/4 : ℝ) * (C:ℝ) * near C j

lemma near_pos (C j : ℕ) (hC : 16 ≤ C) : 0 < near C j := by
  unfold near
  exact_mod_cast (Nat.pow_pos (by omega : 0 < C) : 0 < C^j)
lemma near_far (C j : ℕ) (hC : 16 ≤ C) : near C j < far C j := by
  have hc : (16:ℝ) ≤ C := by exact_mod_cast hC
  have hp := near_pos C j hC
  unfold far
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hp.le]
lemma far_eq (C j : ℕ) : far C j = (3/4:ℝ)*near C (j+1) := by
  simp [far,near,pow_succ]; ring

lemma far_before {C j l : ℕ} (hC : 16 ≤ C) (jl : j < l) : far C j < near C l := by
  have hle : near C (j+1) ≤ near C l := by
    unfold near
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < C) (by omega : j+1 ≤ l)
  rw [far_eq]
  linarith [near_pos C (j+1) hC]

def interval (C : ℕ) (hC : 16 ≤ C) (s : Bool) (i j : ℕ) : PriceInterval :=
  if s then ⟨axis i + near C j, axis i + far C j, by linarith [near_far C j hC]⟩
  else ⟨axis i - far C j, axis i - near C j, by linarith [near_far C j hC]⟩

lemma intervals_order {C : ℕ} (hC : 16 ≤ C) (i : ℕ) {j l : ℕ} (jl : j < l) :
    (interval C hC true i j).hi < (interval C hC true i l).lo ∧
    (interval C hC false i l).hi < (interval C hC false i j).lo := by
  have h := far_before hC jl
  simp only [interval,ite_true,Bool.false_eq_true,ite_false]; constructor <;> linarith

lemma intervals_inside {C k : ℕ} (hC : 16 ≤ C) (s : Bool) (i : Fin (C^k)) (j : Fin k) :
    (host s i).left < (interval C hC s i j).lo ∧
      (interval C hC s i j).hi < (host s i).right := by
  have np : (0:ℝ) < (C^k : ℕ) := near_pos C k hC
  have cp : 0 < near C j := near_pos C j hC
  have off : far C j < near C k := far_before hC j.isLt
  have ib : (i:ℝ)+1 ≤ (C^k:ℕ) := by exact_mod_cast i.isLt
  have ip : (0:ℝ) ≤ (i:ℝ) := by positivity
  change far C j < ((C^k : ℕ):ℝ) at off
  push_cast at off np ib
  cases s <;> simp [host,upper,lower,interval,axis] <;> constructor <;> linarith

end
end AxisParallelGuillotineCuts.Guillotine.Staircase
