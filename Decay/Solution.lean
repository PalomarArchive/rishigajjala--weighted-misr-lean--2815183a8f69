module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite integer schedule of decreasing priorities

There are n successive blocks of d visits. The priority halves between
blocks. The reserve includes all payments from the current visit onwards.
The last theorem bounds the duration of any process whose total reserve
is at most B times the current payment.
-/
namespace GridMW

def priority (n d c : ℕ) : ℕ := if c < n*d then 2^(n-1-c/d) else 0

def reserve (n d c : ℕ) : ℕ := (2*d-c%d) * priority n d c - d

variable {n d c : ℕ}

theorem priority_le (n d c : ℕ) : priority n d c ≤ 2^n := by
  unfold priority
  split
  · exact Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  exact Nat.zero_le _

private theorem active (h : 0 < d) (hc : c < n*d) :
    d < (2*d-c%d) * priority n d c := by
  have rem := Nat.mod_lt c h
  have pos : 0 < priority n d c := by rw [priority,ite_eq_left hc]; exact Nat.two_pow_pos _
  exact lt_of_lt_of_le (by omega : d < 2*d-c%d) (Nat.le_mul_of_pos_right _ pos)

private theorem restore (h : 0 < d) (hc : c < n*d) :
    reserve n d c + d = (2*d-c%d) * priority n d c :=
  Nat.sub_add_cancel (active h hc).le

theorem reserve_zero (h : 0 < d) : reserve n d c = 0 ↔ n*d ≤ c := by
  by_cases hc : c < n*d
  · exact iff_of_false (Nat.ne_of_gt (Nat.sub_pos_of_lt (active h hc))) hc.not_ge
  simp [reserve,priority,hc,le_of_not_gt hc]

theorem reserve_cap (h : 0 < d) : reserve n d c ≤ 2*d*priority n d c := by
  by_cases hc : c < n*d
  · apply (Nat.le_add_right (reserve n d c) d).trans
    rw [restore h hc]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [(reserve_zero h).mpr (le_of_not_gt hc)]
  exact Nat.zero_le _

theorem reserve_start (n d : ℕ) : reserve n d 0 ≤ d*2^n := by
  by_cases h : 0 < n*d
  · have pos : 0 < n := Nat.pos_of_mul_pos_right h
    apply (Nat.sub_le _ _).trans
    rw [priority,ite_eq_left h,Nat.zero_mod,Nat.zero_div,Nat.sub_zero,Nat.sub_zero]
    have e : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
    rw [e]
    exact le_of_eq (by ring)
  simp [reserve,priority,h]

theorem reserve_step (h : 0 < d) :
    reserve n d (c+1) + priority n d c = reserve n d c := by
  by_cases hc : c < n*d
  · have below := (Nat.div_lt_iff_lt_mul h).mpr hc
    have cur := restore h hc
    have div := Nat.succ_div (a := c) (b := d)
    have old := Nat.mod_add_div c d
    have new := Nat.mod_add_div (c+1) d
    by_cases endBlock : d ∣ c+1
    · rw [ite_eq_left endBlock] at div
      have zero := Nat.mod_eq_zero_of_dvd endBlock
      rw [div,Nat.mul_succ] at new
      have a : 2*d-c%d = d+1 := by omega
      rw [a,Nat.succ_mul] at cur
      have tail : reserve n d (c+1) + d = d*priority n d c := by
        by_cases next : c+1 < n*d
        · have small := (Nat.div_lt_iff_lt_mul h).mpr next
          have e : n-1-c/d = (n-1-(c+1)/d)+1 := by omega
          rw [restore h next,zero,Nat.sub_zero,priority,priority,ite_eq_left next,ite_eq_left hc,
            e,pow_succ]
          ring
        have large := mt (Nat.div_lt_iff_lt_mul h).mp next
        have e : n-1-c/d = 0 := by omega
        rw [(reserve_zero h).mpr (le_of_not_gt next),priority,ite_eq_left hc,e,pow_zero,mul_one,zero_add]
      omega
    simp only [ite_eq_right endBlock,Nat.add_zero] at div
    rw [div] at new
    have next := (Nat.div_lt_iff_lt_mul h).mp (div.trans_lt below)
    have eq : priority n d (c+1) = priority n d c := by
      simp only [priority,ite_eq_left next,ite_eq_left hc,div]
    have a : 2*d-c%d = (2*d-(c+1)%d)+1 := by have := Nat.mod_lt (c+1) h; omega
    rw [a,Nat.succ_mul] at cur
    have tail := restore h next
    rw [eq] at tail
    omega
  rw [(reserve_zero h).mpr (by omega),(reserve_zero h).mpr (by omega),priority,ite_eq_right hc]

/-- During B steps each payment times B is at least the final reserve. -/
theorem blocks {B n : ℕ} {F M : ℕ → ℕ} (pos : 0 < B)
    (step : ∀ k, F (k+1) + M k = F k) (bound : ∀ k, F k ≤ B * M k)
    (start : F 0 ≤ n^2 * 2^n) : F (3*n*B) = 0 := by
  have decreasing : Antitone F :=
    antitone_nat_of_succ_le fun k => (Nat.le_add_right _ _).trans (step k).le
  have half (k : ℕ) : 2 * F (k+B) ≤ F k := by
    have pay (i : ℕ) (hi : i ≤ B) : B * F (k+i) + i * F (k+B) ≤ B * F k := by
      induction i with
      | zero => simp
      | succ i ih =>
        have prev := ih (by omega)
        have lower := (decreasing (show k+i ≤ k+B by omega)).trans (bound (k+i))
        have eq := congrArg (B * ·) (step (k+i))
        rw [Nat.mul_add] at eq
        rw [Nat.succ_mul,← Nat.add_assoc k i 1]
        omega
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [two_mul,Nat.mul_add]
    exact pay B le_rfl
  have decay (r : ℕ) : 2^r * F (r*B) ≤ F 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,Nat.succ_mul,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half _)).trans ih
  have small : n^2 * 2^n < 2^(3*n) := by
    have strict := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := n)) (by decide : 2 ≠ 0))
      (Nat.two_pow_pos n)
    rw [← pow_mul,← pow_add,show n*2+n = 3*n by omega] at strict
    exact strict
  by_contra h
  exact small.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans
    ((decay (3*n)).trans start))

end GridMW
