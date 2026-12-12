module

public import Small.Grid
public import Separator.Size
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Trial and depth budgets

One board and one menu serve the entire recursion below a short list.
The depth invariant uses the factor 2/3 without rounding the number of
ordinary comparison members.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

structure Plan (B : Problem) where
  grid : Grid
  h : ℕ
  q : ℕ
  board : frame B.Q ∈ windows grid
  small : (grid false).card ^ 2 * (grid true).card ^ 2 ≤ 2^h
  large : 2 ≤ q

def bits (V : Ids) : ℕ := Nat.log2 (2 * (V.card+1)) + 1
def depth (V : Ids) : ℕ := 2 * bits V
def divisor (V : Ids) (θ : ℝ) : ℕ := ⌈(depth V : ℝ) / θ⌉₊ + 2

theorem bits_bound (V : Ids) : 2 * (V.card+1) ≤ 2 ^ bits V :=
  ((Nat.log2_lt (by omega : 2 * (V.card+1) ≠ 0)).mp (Nat.lt_succ_self _)).le

theorem grid_bound (B : Problem) (V : Ids) :
    (coords B V false).card ^ 2 * (coords B V true).card ^ 2 ≤ 2 ^ (4 * bits V) := by
  have c (a : Bool) := Nat.pow_le_pow_left ((coords_card B V a).trans (bits_bound V)) 2
  apply (Nat.mul_le_mul (c false) (c true)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def plan (B : Problem) (V : Ids) (θ : ℝ) : Plan B where
  grid := coords B V
  h := 4 * bits V
  q := divisor V θ
  board := root_grid _ _
  small := grid_bound _ _
  large := by unfold divisor; omega

variable {B : Problem} {V : Ids} {θ : ℝ} {m n r : ℕ}

def Plan.budget (p : Plan B) := coefficient (4 * 8^B.d) * p.q * (p.h+1)

def Plan.menu (p : Plan B) := trials (boxes B.Q p.grid) p.budget

theorem Plan.positive (p : Plan B) : 0 < (p.q : ℝ) := by
  have := p.large
  exact Nat.cast_pos.mpr (by omega)

theorem Plan.menu_card (p : Plan B) : p.menu.card ≤ (2^p.h+1)^p.budget := by
  refine (trials_card _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _)
  exact card_image_le.trans ((windows_card _).le.trans p.small)

theorem Plan.admissible (p : Plan B) {Q : Finset Box} (s : Q.card ≤ p.budget)
    (g : ∀ T ∈ Q, T.within B.Q ∧ Bands.OnGrid (p.grid false) (p.grid true) T) :
    Q ∈ p.menu :=
  mem_trials (fun T ht => mem_boxes (g T ht).2) s

theorem divisor_upper (V : Ids) (h : 0 < θ) :
    (divisor V θ : ℝ) < (depth V : ℝ) / θ + 3 := by
  have u := Nat.ceil_lt_add_one (show (0:ℝ) ≤ depth V / θ by positivity)
  rw [divisor,Nat.cast_add]
  norm_num
  linarith

theorem depth_charge (V : Ids) (h : 0 < θ) : (depth V : ℝ) / divisor V θ ≤ θ := by
  have p : 0 < (divisor V θ : ℝ) := by unfold divisor; positivity
  apply (div_le_iff₀ p).mpr
  rw [mul_comm]
  apply (div_le_iff₀ h).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ 2))

def Enough (n m : ℕ) := 2^n * m ≤ 3^n

theorem enough_start (s : m ≤ V.card) : Enough (depth V) m := by
  have e : m ≤ 2 ^ bits V := le_trans (by omega) (bits_bound V)
  unfold Enough depth
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem Enough.step (b : Enough (n+1) m) (c : 3*r ≤ 2*m) : Enough n r := by
  unfold Enough at *
  have bound := Nat.mul_le_mul_left (2^n) c
  rw [pow_succ,pow_succ,Nat.mul_assoc] at b
  have move : 2^n * (3*r) = 3 * (2^n * r) := by ring
  rw [move] at bound
  rw [Nat.mul_comm _ 3] at b
  exact Nat.le_of_mul_le_mul_left (bound.trans b) (by decide)

theorem Enough.zero (b : Enough 0 m) : m ≤ 1 := by simpa [Enough] using b

end Short
