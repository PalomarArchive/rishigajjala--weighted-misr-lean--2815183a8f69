module

public import Layer.Cache
public import Layer.Grid

@[expose] public section

/-! Polynomial majorants with exponents depending only on the prescribed
ranking height. The short-list bound is independent of the original
number of input labels. -/
open Faces
namespace Layer
set_option autoImplicit false

def keyExponent (t : ℕ) := 12 * bagBound t + (15 + 12)

def listDegree (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
      let k := listDegree t i
      k + (keyExponent t + (k+1) * (4 * bagBound t) + 4) + 1

def listExponent (t : ℕ) := listDegree t t

def stateExponent (t : ℕ) :=
  let b := bagBound t + 1
  b + (b * 2 + 16 * b) + 1

def menuExponent (t : ℕ) := stateExponent t + 12 + 1

def recordExponent (t : ℕ) :=
  bagBound t + 4 + menuExponent t * ((bagBound t+1)^2)

def tableExponent (t : ℕ) :=
  stateExponent t + menuExponent t + recordExponent t + 12

namespace Power
variable {P x y i j g J n : ℕ}

theorem mul (hx : x ≤ P^i) (hy : y ≤ P^j) : x*y ≤ P^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem pow (hx : x ≤ P^i) (k : ℕ) : x^k ≤ P^(i*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx k

theorem raise (hp : 2 ≤ P) (hx : x ≤ P^i) (e : i ≤ j) : x ≤ P^j :=
  hx.trans (Nat.pow_le_pow_right (by omega) e)

theorem add (hp : 2 ≤ P) (hx : x ≤ P^i) (hy : y ≤ P^j) :
    x+y ≤ P^(i+j+1) := by
  have a : x ≤ P^(i+j) := raise hp hx (by omega)
  have b : y ≤ P^(i+j) := raise hp hy (by omega)
  rw [pow_succ]
  exact (show x + y ≤ P^(i+j) * 2 by omega).trans (Nat.mul_le_mul_left _ hp)

theorem succ (hp : 2 ≤ P) (hx : x ≤ P^i) : x+1 ≤ P^(i+1) :=
  add hp hx (show 1 ≤ P^0 by simp)

theorem unit (hx : x ≤ P) : x ≤ P^1 := by simpa

theorem four (hp : 2 ≤ P) : 4 ≤ P^2 := Nat.pow_le_pow_left hp 2

theorem capacity_le (hp : 2 ≤ P) (hg : g+1 ≤ P) : capacity g ≤ P^4 :=
  pow (mul (unit hp) (unit hg)) 2

theorem answer_le (hp : 2 ≤ P) (hg : g+1 ≤ P) (hj : J ≤ P) :
    answerBound g J ≤ P^12 :=
  pow (succ hp (mul (capacity_le hp hg) (unit hj))) 2

theorem key_le (t : ℕ) (hp : 2 ≤ P) (hg : g+2 ≤ P) (hj : J ≤ P) :
    keyBound g J t ≤ P^(keyExponent t) := by
  have v : 4*g+5 ≤ P^3 :=
    (show 4*g+5 ≤ 4*(g+2) by omega).trans (mul (four hp) (unit hg))
  have b : (4*g+5)^4 ≤ P^12 := pow v 4
  exact mul (pow b _) (mul (succ hp (mul b (four hp))) (answer_le hp (by omega) hj))

theorem growth_le (t k : ℕ) (hp : 2 ≤ P) (hg : g+2 ≤ P) (hj : J ≤ P) :
    growth g J t k ≤ P^(listDegree t k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [growth,listDegree]
    exact add hp ih (mul (mul (key_le t hp hg hj)
      (pow (succ hp ih) _)) (capacity_le hp (by omega)))

theorem harmless (hp : 2 ≤ P) (k : ℕ) : k ≤ P^k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact succ hp ih

theorem state_le (t : ℕ) (hp : 2 ≤ P) (hn : n+1 ≤ P) :
    stateBound n t ≤ P^(stateExponent t) := by
  let b := bagBound t + 1
  exact succ hp (mul (Nat.pow_le_pow_left (show n ≤ P by omega) b)
    (mul (pow (harmless hp b) 2) (Nat.pow_le_pow_left hn (16*b))))

theorem menu_le (t : ℕ) (hp : 2 ≤ P) (hn : n+1 ≤ P) (hg : g+1 ≤ P) (hj : J ≤ P) :
    menuBound n g J t ≤ P^(menuExponent t) :=
  succ hp (mul (state_le t hp hn) (answer_le hp hg hj))

theorem record_le (t : ℕ) (hp : 2 ≤ P) (hn : n+1 ≤ P) (hg : g+1 ≤ P) (hj : J ≤ P) :
    recordBound n g J t ≤ P^(recordExponent t) := by
  have h : n ≤ P := by omega
  exact mul (mul (Nat.pow_le_pow_left h (bagBound t)) (succ hp (mul (unit h) (four hp))))
    (pow (menu_le t hp hn hg hj) _)

end Power

theorem list_power (g J t : ℕ) : listBound g J t ≤ (g+J+2)^listExponent t :=
  Power.growth_le t t (by omega) (by omega) (by omega)

theorem state_power (n g J t : ℕ) : stateBound n t ≤ (n+g+J+2)^tableExponent t :=
  Power.raise (by omega) (Power.state_le t (by omega) (by omega))
    (by unfold tableExponent; omega)

theorem answer_power (n g J t : ℕ) : answerBound g J ≤ (n+g+J+2)^tableExponent t :=
  Power.raise (by omega) (Power.answer_le (by omega) (by omega) (by omega))
    (by unfold tableExponent; omega)

theorem menu_power (n g J t : ℕ) : menuBound n g J t ≤ (n+g+J+2)^tableExponent t :=
  Power.raise (by omega) (Power.menu_le t (by omega) (by omega) (by omega) (by omega))
    (by unfold tableExponent; omega)

theorem record_power (n g J t : ℕ) : recordBound n g J t ≤ (n+g+J+2)^tableExponent t :=
  Power.raise (by omega) (Power.record_le t (by omega) (by omega) (by omega) (by omega))
    (by unfold tableExponent; omega)

theorem call_power (n g J t : ℕ) : callBound n g J t ≤ (n+g+J+2)^tableExponent t := by
  apply Power.raise (i := stateExponent t + menuExponent t) (by omega) _
    (by unfold tableExponent; omega)
  exact Power.mul (Power.state_le t (by omega) (by omega))
    (Power.menu_le t (by omega) (by omega) (by omega) (by omega))

end Layer
