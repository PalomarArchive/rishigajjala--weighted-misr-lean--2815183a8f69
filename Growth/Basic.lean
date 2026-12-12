module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

/-- A single polynomial bound uniform over the entire index type.
Using n+2 for the base covers n=0 and absorbs constant factors. -/
def Poly {ι : Type*} (b f : ι → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ (b i + 2)^k

def len {ι : Type*} (b : ι → ℕ) (i : ι) := Nat.clog 2 (b i + 2)

variable {ι : Type*} {b f g h : ι → ℕ}

lemma refl (b : ι → ℕ) : Poly b b := ⟨1,by simp⟩

lemma const (b : ι → ℕ) (c : ℕ) : Poly b (fun _ => c) := by
  refine ⟨c,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ?_ _)⟩
  omega

lemma Poly.mono (x : Poly b f) (p : ∀ i, g i ≤ f i) : Poly b g :=
  let ⟨k,hk⟩ := x
  ⟨k,fun i => (p i).trans (hk i)⟩

lemma Poly.add (x : Poly b f) (y : Poly b g) : Poly b (fun i => f i + g i) := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨c,hc⟩ := y
  refine ⟨(a+c)+1,?_⟩
  intro i
  have h : 0 < b i + 2 := by omega
  have l := (ha i).trans (Nat.pow_le_pow_right h (Nat.le_add_right a c))
  have r := (hc i).trans (Nat.pow_le_pow_right h (Nat.le_add_left c a))
  rw [pow_succ]
  apply (Nat.add_le_add l r).trans
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

lemma Poly.mul (x : Poly b f) (y : Poly b g) : Poly b (fun i => f i * g i) := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨c,hc⟩ := y
  exact ⟨a+c,fun i => (Nat.mul_le_mul (ha i) (hc i)).trans_eq (pow_add ..).symm⟩

lemma Poly.pow (x : Poly b f) (k : ℕ) : Poly b (fun i => f i ^ k) := by
  obtain ⟨a,ha⟩ := x
  exact ⟨a*k,fun i => (Nat.pow_le_pow_left (ha i) k).trans_eq (pow_mul ..).symm⟩

lemma Poly.comp (x : Poly b f) (y : Poly f g) : Poly b g := by
  obtain ⟨a,ha⟩ := y
  exact ((x.add (const b 2)).pow a).mono ha

lemma Poly.pull {κ : Type*} (x : Poly b f) (g : κ → ι) :
    Poly (fun k => b (g k)) (fun k => f (g k)) := by
  obtain ⟨a,ha⟩ := x
  exact ⟨a, fun k => ha (g k)⟩

lemma len_bound (b : ι → ℕ) (i : ι) : b i + 2 ≤ 2^len b i :=
  Nat.le_pow_clog (by decide) _

lemma len_poly (b : ι → ℕ) : Poly b (len b) :=
  ⟨1,fun i => by
    rw [pow_one]
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le⟩

lemma len_upper (b : ι → ℕ) (i : ι) : 2^len b i ≤ 2 * (b i + 2) := by
  have p : 1 < b i + 2 := by omega
  have t : 0 < len b i := Nat.clog_pos (by decide) p
  have q : 2^(len b i).pred < b i + 2 := Nat.pow_pred_clog_lt_self 2 p
  calc
    _ = 2^((len b i).pred+1) := by rw [← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos t]
    _ = 2 * 2^(len b i).pred := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ q.le

lemma Poly.log (x : Poly b f) : Poly (len b) (len f) := by
  obtain ⟨a,ha⟩ := x.add (const b 2)
  refine ((refl (len b)).mul (const _ a)).mono ?_
  intro i
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact (ha i).trans (Nat.pow_le_pow_left (len_bound b i) a)

end Growth
