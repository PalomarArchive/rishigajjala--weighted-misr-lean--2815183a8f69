module

public import LPShare.Solution
public import LPShare.Dyadic
public import MWISR.TickDefs

@[expose] public section

/-!
# Fractional bits for portions and coordinates

All scales are at most `4^L`. A payment multiplies a reserve by a bill,
then divides by `1024` times the parent scale. The fictitious parent of
the top scale has zero bill, so it contributes no denominator. We retain
the same dyadic grid for every label, scale and sign at each stage.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
open ShareProof
set_option autoImplicit false
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {w v i : ℕ} {u : Finset ℕ} {r : Values}

/-- Common precision after `k` scales, including the fictitious zero table at k = 0. -/
def stageBits (L k : ℕ) := (2^k-1) * (10+2*L)

def shareBits (L : ℕ) := (2^(L+1)-1) * (10+2*L)

def tickBits (L : ℕ) := shareBits L + 2*L + 12

theorem stageBits_succ (L k : ℕ) :
    stageBits L (k+1) = stageBits L k + stageBits L k + (10+2*L) := by
  have p : 0 < 2^k := by positivity
  have e : 2^(k+1)-1 = 2*(2^k-1)+1 := by rw [pow_succ]; omega
  unfold stageBits
  rw [e]
  ring

theorem scale_eq_pow (hw : w ∈ scales L) :
    ∃ k ≤ 2*L, (w : ℝ) = (2:ℝ)^k := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
  rw [mem_range] at hk
  refine ⟨2*k,by omega,?_⟩
  rw [pow_mul]
  push_cast
  norm_num

variable {b : ℕ}

theorem used_bits (ha : ∀ v i e, Dyadic b (a v i e)) (u : Finset ℕ) (i : ℕ) :
    Dyadic b (used a u i) :=
  Dyadic.sum fun v _ => Dyadic.sum fun d _ => ha v i d

theorem bill_bits (G : GeoCert s R m L) (ha : ∀ v i e, Dyadic b (a v i e))
    (v : ℕ) (d : Bool) (j : ℕ) : Dyadic b (G.bill a v d j) :=
  Dyadic.sum fun i _ => Dyadic.sum fun e _ => (ha v i e).cond _

theorem request_bits (P : Stage G a u) (hu : u ⊆ scales L)
    (ha : ∀ v i e, Dyadic b (a v i e)) (hr : ∀ i, Dyadic b (r i))
    (w i : ℕ) (d : Bool) :
    Dyadic (b+b+(10+2*L)) (request G a w r i d) := by
  by_cases hp : 4*w ∈ u
  · obtain ⟨k,hk,e⟩ := scale_eq_pow (hu hp)
    have h := ((hr i).mul (bill_bits G ha (4*w) d i)).div_pow (10+k)
    have denom : 1024 * ((4*w : ℕ) : ℝ) = (2:ℝ)^(10+k) := by
      rw [pow_add,e]
      norm_num
    rw [request,denom]
    exact h.mono (by omega)
  · have h : G.bill a (4*w) d i = 0 := by
      simp [GeoCert.bill,P.absent _ hp]
    rw [request,h,mul_zero,zero_div]
    exact Dyadic.zero _

theorem step_bits (P : Stage G a u) (hu : u ⊆ scales L)
    (ha : ∀ v i e, Dyadic b (a v i e)) (w v i : ℕ) (d : Bool) :
    Dyadic (b+b+(10+2*L)) (step G u w a v i d) := by
  let r := fun i => (m i : ℝ) - used a u i
  have hr : ∀ i, Dyadic b (r i) :=
    fun i => (Dyadic.nat _ _).sub (used_bits ha u i)
  have hq := request_bits P hu ha hr w i
  have hle : b ≤ b+b+(10+2*L) := by omega
  by_cases hv : v = w
  · subst v
    have hrest := ((hr i).mono hle).sub (Dyadic.sum (S := (univ : Finset Bool))
      (f := request G a w r i) fun e _ => hq e)
    change Dyadic _ (row G a w r w i d)
    simp only [row,ite_true]
    exact ((hq d).add (hrest.cond _)).cond _
  · rw [step,row_keep _ _ _ _ _ hv]
    exact (ha _ _ _).mono hle

theorem descend_bits (G : GeoCert s R m L) (u : Finset ℕ) (h : u ⊆ scales L) :
    ∀ v i e, Dyadic (stageBits L u.card) (descend G u v i e) := by
  induction u using Finset.induction_on_min with
  | empty =>
    rw [descend_empty]
    exact fun _ _ _ => Dyadic.zero _
  | insert w u hu ih =>
    have hwu : w ∉ u := fun hw => lt_irrefl _ (hu _ hw)
    have hs := (subset_insert w u).trans h
    rw [descend_insert G hu,card_insert_of_notMem hwu,stageBits_succ]
    exact step_bits (descend_ok G u hs) hs (ih hs) w

theorem allocate_bits (G : GeoCert s R m L) (v i : ℕ) (d : Bool) :
    Dyadic (shareBits L) (allocate G v i d) := by
  have h : (scales L).card ≤ L+1 :=
    card_image_le.trans (le_of_eq (card_range _))
  apply (descend_bits G _ (Finset.Subset.refl _) v i d).mono
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) h) _)

theorem z_bits (G : GeoCert s R m L) (t : Bool × ℕ) (i : ℕ) :
    Dyadic (shareBits L + 2*L) (G.z (allocate G) t i) := by
  apply Dyadic.sum
  intro v hv
  obtain ⟨k,hk,e⟩ := scale_eq_pow hv
  rw [e]
  exact (((allocate_bits G v i t.1).div_pow k).mono (Nat.add_le_add_left hk _)).cond _

theorem tick_bits (G : GeoCert s R m L) (t : Bool × ℕ) (i : ℕ) :
    Dyadic (tickBits L) (G.z (allocate G) t i / 4096) := by
  rw [show (4096 : ℝ) = 2^12 by norm_num]
  exact (z_bits G t i).div_pow _

theorem product_bits (G : GeoCert s R m L) (t : Bool × ℕ) (i j : ℕ) :
    Dyadic (2*tickBits L)
      ((G.z (allocate G) t i / 4096) * (G.z (allocate G) t j / 4096)) := by
  rw [two_mul]
  exact (tick_bits G t i).mul (tick_bits G t j)

end MWISR.LPShare
