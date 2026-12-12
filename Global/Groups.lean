module

public import Global.Bounds

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

def Board.best (A : Board) : ℝ :=
  if h : A.labels.Nonempty then A.labels.sup' h A.w else 1

lemma Board.Valid.top_pos (h : A.Valid) : 0 < A.best := by
  unfold Board.best
  split
  next hn =>
    obtain ⟨i,hi⟩ := hn
    exact (h.weights _ hi).trans_le (le_sup' A.w hi)
  next => exact zero_lt_one

lemma Board.le_top (A : Board) (hi : i ∈ A.labels) : A.w i ≤ A.best := by
  rw [Board.best,dite_eq_left (show A.labels.Nonempty from ⟨i,hi⟩)]
  exact le_sup' _ hi

lemma Scale.Valid.trials {a : Scale} {n : ℕ} (h : a.Valid n) : 0 < a.T := by
  by_contra! no
  have m := h.avg
  norm_num [Nat.eq_zero_of_le_zero no] at m

def Board.visible (A : Board) (i : ℕ) := A.scale.α * A.best ≤ (A.labels.card:ℝ) * A.w i

def Board.options (A : Board) (i : ℕ) :=
  (range (A.scale.D-4)).filter fun k => A.scale.Γ^k * A.w i ≤ A.best

def Board.bucket (A : Board) (i : ℕ) :=
  if h : (A.options i).Nonempty then (A.options i).max' h else 0

lemma Board.Valid.option (h : A.Valid) (hi : i ∈ A.labels) :
    A.bucket i ∈ A.options i := by
  have hc : (A.options i).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩⟩
    · have := h.scales.large
      omega
    · simpa using A.le_top hi
  rw [Board.bucket,dite_eq_left hc]
  exact max'_mem _ _

lemma Board.Valid.bin (h : A.Valid) (hi : i ∈ A.labels) (hv : A.visible i) :
    A.scale.Γ^A.bucket i * A.w i ≤ A.best ∧
      A.best < A.scale.Γ^(A.bucket i+1) * A.w i := by
  obtain ⟨m,le⟩ := mem_filter.mp (h.option hi)
  have limit := mem_range.mp m
  refine ⟨le,?_⟩
  by_cases q : A.bucket i + 1 < A.scale.D-4
  · by_contra! n
    have z : A.bucket i + 1 ∈ A.options i := mem_filter.mpr ⟨mem_range.mpr q,n⟩
    have ne : (A.options i).Nonempty := ⟨_,z⟩
    have hh : A.bucket i + 1 ≤ A.bucket i := by
      calc
        _ ≤ (A.options i).max' ne := le_max' _ _ z
        _ = _ := (dite_eq_left ne).symm
    omega
  · have e : A.bucket i+1 = A.scale.D-4 := by omega
    rw [e]
    have g : A.scale.α * A.best < A.scale.α * (A.scale.Γ^(A.scale.D-4) * A.w i) := by
      calc
        _ ≤ (A.labels.card:ℝ) * A.w i := hv
        _ < (2^(A.scale.D-4)*A.scale.α) * A.w i :=
          mul_lt_mul_of_pos_right h.scales.groups (h.weights _ hi)
        _ = A.scale.α * (2^(A.scale.D-4) * A.w i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) h.scales.Γtwo _) (h.weights _ hi).le) h.scales.pos.le
    exact lt_of_mul_lt_mul_left g h.scales.pos.le

def Board.selected (A : Board) (r i : ℕ) :=
  A.visible i ∧ (A.bucket i+r)%A.scale.T ≠ 0

def Board.index (A : Board) (r i : ℕ) := (A.bucket i+r)/A.scale.T

def Board.tariff (A : Board) (r j : ℕ) : ℝ :=
  if j ≤ A.scale.D then
    A.best * A.scale.Γ^r / A.scale.Γ^((A.scale.D-j+1)*A.scale.T)
  else A.best * A.scale.Γ

def Board.trial (A : Board) (r : ℕ) : Trial :=
  ⟨fun i => if A.selected r i then A.scale.D - A.index r i else 0,
   A.tariff r,fun j => A.scale.Γ^A.scale.T * A.tariff r j⟩

lemma Board.Valid.index (h : A.Valid) (hr : r < A.scale.T) (hi : i ∈ A.labels) :
    A.index r i < A.scale.D := by
  apply (Nat.div_lt_iff_lt_mul h.scales.trials).mpr
  have k := mem_range.mp (mem_filter.mp (h.option hi)).1
  have d := h.scales.large
  have t : (A.scale.D-1) * 1 ≤ (A.scale.D-1) * A.scale.T :=
    Nat.mul_le_mul_left _ h.scales.trials
  have eq : (A.scale.D-1)*A.scale.T + A.scale.T = A.scale.D*A.scale.T := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ A.scale.D)]
  omega

lemma Board.Valid.kept_iff (h : A.Valid) (hr : r < A.scale.T) (hi : i ∈ A.labels) :
    0 < (A.trial r).tag i ↔ A.selected r i := by
  have e := h.index hr hi
  simp only [Board.trial]
  split
  next s => exact iff_of_true (by omega) s
  next n => simp [n]

lemma Board.Valid.window (h : A.Valid) (hr : r < A.scale.T) (hi : i ∈ A.labels)
    (seen : 0 < (A.trial r).tag i) :
    (A.scale.D - (A.trial r).tag i)*A.scale.T < A.bucket i + r ∧
    A.bucket i + r < (A.scale.D - (A.trial r).tag i+1)*A.scale.T := by
  have ok := (h.kept_iff hr hi).mp seen
  simp only [Board.trial,ite_eq_left ok,Nat.sub_sub_self (h.index hr hi).le]
  have tp := h.scales.trials
  constructor
  · have a := Nat.div_add_mod (A.bucket i+r) A.scale.T
    have d := ok.2
    rw [Nat.mul_comm] at a
    unfold Board.index
    omega
  · exact (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self _)

end GridMW
