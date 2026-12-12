module

public import Global.Recurse

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {a : Scale} {n : ℕ}

lemma Scale.Valid.depth (h : a.Valid n) :
    (limit a a.D a.D : ℝ) ≤ a.L := by
  unfold limit Scale.L
  push_cast
  have s : 2 ≤ (a.D : ℝ) := by linarith [h.dreal]
  have t : (a.D:ℝ)^3 ≤ (a.D:ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith only [s,t,mul_nonneg (sub_nonneg.mpr s) (sq_nonneg (a.D:ℝ)),
    mul_nonneg (show (0:ℝ) ≤ a.D by positivity) (sub_nonneg.mpr s)]

lemma Scale.mass_price (a : Scale) : (a.D : ℝ) * (a.D:ℝ)^3 = a.L := by
  unfold Scale.L
  ring

lemma Scale.Valid.flexible (h : a.Valid n) : (2097152:ℝ) ≤ (a.D:ℝ)^3 := by
  exact le_trans (by norm_num : (2097152:ℝ) ≤ (262144:ℝ)^3)
    (pow_le_pow_left₀ (by norm_num) h.dreal _)

lemma Scale.Valid.bill_bound (h : a.Valid n) {m w total : ℝ}
    (t : 0 ≤ total) (hm : m ≤ (a.D:ℝ)^3 * total) (hw : w ≤ total) :
    expense a a.D m w ≤ 2 * (a.L/a.Γ) * total := by
  unfold expense
  have t1 := mul_le_mul_of_nonneg_left hm
    (div_nonneg (Nat.cast_nonneg (α := ℝ) a.D) h.gp.le)
  have t2 := mul_le_mul_of_nonneg_left hw (div_nonneg h.lp.le h.gp.le)
  have t3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a.mass_price.le h.gp.le) t
  simp only [div_eq_mul_inv] at *
  linarith only [t1,t2,t3]

lemma Scale.Valid.cost (h : a.Valid n) :
    2 * effort a a.D a.D + 8 * a.L^4 * (4 * (a.L / a.Γ)) ≤ a.α := by
  have pos := h.dpos
  have d1 : (1:ℝ) ≤ a.D := by linarith [h.dreal]
  have e : ((2 * (a.D:ℝ) + 4 * a.D * a.D) / a.L) * a.D ≤ 6 := by
    rw [div_mul_eq_mul_div,(div_le_iff₀ h.lp)]
    have l : (a.D:ℝ)^3 ≤ a.L := pow_le_pow_right₀ d1 (show 3 ≤ 4 by decide)
    have s : (a.D:ℝ)^2 ≤ a.L := pow_le_pow_right₀ d1 (show 2 ≤ 4 by decide)
    linarith only [l,s]
  have b (k : ℕ) (hk : k+1 ≤ 8) : (a.L^k / a.Γ) * a.D ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h.gp,one_mul]
    calc
      _ ≤ a.L^k * a.L := mul_le_mul_of_nonneg_left h.lge (pow_nonneg h.lp.le k)
      _ = a.L^(k+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith [h.ltwo]) hk
  have b1 := b 1 (by decide)
  have b5 := b 5 (by decide)
  apply le_of_mul_le_mul_right _ pos
  unfold effort
  simp only [div_eq_mul_inv] at e b1 b5 ⊢
  linarith only [e,b1,b5,h.ratio]

lemma Scale.Valid.ratio_bound (h : a.Valid n) {ε total ans : ℝ}
    (ht : 0 ≤ total) (he : 0 < ε) (tune : 10 * (2+ε) * a.α ≤ ε)
    (approx : (1-2*a.α)*((1-3*a.α)*total) ≤ 2*ans) :
    total / (2+ε) ≤ ans := by
  have hg : 0 < 2+ε := by linarith
  have hα := h.pos
  have hv : 2 ≤ (1-2*a.α)*(1-3*a.α)*(2+ε) := by
    linarith only [he,tune,show 0 ≤ a.α^2 * (2+ε) by positivity]
  apply (div_le_iff₀ hg).mpr
  linarith only [mul_le_mul_of_nonneg_right hv ht, mul_le_mul_of_nonneg_right approx hg.le]

end GridMW
