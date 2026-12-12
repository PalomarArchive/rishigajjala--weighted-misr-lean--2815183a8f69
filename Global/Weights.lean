module

public import Global.Groups

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

lemma Board.tag_le (A : Board) (r i : ℕ) : (A.trial r).tag i ≤ A.scale.D := by
  simp only [Board.trial]
  split <;> omega

lemma Board.Valid.tariff (h : A.Valid) (r j : ℕ) : 0 < A.tariff r j := by
  have hp := h.scales.gp
  have ht := h.top_pos
  unfold Board.tariff
  split <;> positivity

lemma Board.Valid.bracket (h : A.Valid) (hi : i ∈ A.labels) (v : A.visible i)
    (r : ℕ) :
    A.scale.Γ^(A.bucket i+r) * A.w i ≤ A.best * A.scale.Γ^r ∧
      A.best * A.scale.Γ^r ≤ A.scale.Γ^(A.bucket i+r+1) * A.w i := by
  obtain ⟨lo,up⟩ := h.bin hi v
  have hr := pow_nonneg h.scales.gp.le r
  constructor
  · rw [pow_add, mul_right_comm]
    exact mul_le_mul_of_nonneg_right lo hr
  · rw [show A.bucket i+r+1 = A.bucket i+1+r by omega,pow_add,mul_right_comm]
    exact mul_le_mul_of_nonneg_right up.le hr

lemma Board.Valid.validTrial (h : A.Valid) (hr : r < A.scale.T) : (A.trial r).Valid A := by
  have g := h.scales.gp
  have ge : 1 ≤ A.scale.Γ := by linarith [h.scales.Γtwo]
  refine ⟨fun i _ => A.tag_le r i, h.tariff r,?_,fun _ => le_rfl,?_,?_⟩
  · intro k
    exact le_mul_of_one_le_left (h.tariff r k).le (one_le_pow₀ ge)
  · intro i hi seen
    obtain ⟨lo,up⟩ := h.bracket hi ((h.kept_iff hr hi).mp seen).1 r
    obtain ⟨a,b⟩ := h.window hr hi seen
    let j := (A.trial r).tag i
    have jj : j ≤ A.scale.D := A.tag_le r i
    change A.tariff r j ≤ A.w i ∧ A.w i ≤ A.scale.Γ^A.scale.T * A.tariff r j
    unfold Board.tariff
    rw [ite_eq_left jj]
    have large := pow_pos g ((A.scale.D-j+1)*A.scale.T)
    constructor
    · rw [div_le_iff₀ large,mul_comm (A.w i)]
      exact up.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge b) (h.weights i hi).le)
    · rw [← mul_div_assoc,le_div_iff₀ large,Nat.add_mul,one_mul,pow_add _ ((A.scale.D-j)*_)]
      calc
        _ = A.scale.Γ^A.scale.T * (A.scale.Γ^((A.scale.D-j)*A.scale.T) * A.w i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge a.le) (h.weights i hi).le).trans lo)
          (pow_nonneg g.le _)
  · intro j i hi seen later
    have lo := (h.bracket hi ((h.kept_iff hr hi).mp seen).1 r).1
    have a := (h.window hr hi seen).1
    change A.w i ≤ A.tariff r j / A.scale.Γ
    rw [le_div_iff₀ g,Board.tariff]
    split
    next jj =>
      have big : (A.scale.D-j+1)*A.scale.T+1 ≤ A.bucket i+r :=
        Nat.succ_le_of_lt ((Nat.mul_le_mul_right A.scale.T
          (show A.scale.D-j+1 ≤ A.scale.D-(A.trial r).tag i by omega)).trans_lt a)
      apply (le_div_iff₀ (pow_pos g _)).mpr
      calc
        _ = A.scale.Γ^((A.scale.D-j+1)*A.scale.T+1)*A.w i := by rw [pow_succ]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ge big) (h.weights _ hi).le).trans lo
    next => exact mul_le_mul_of_nonneg_right (A.le_top hi) g.le

end GridMW
