module

public import Counting.Visits

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Points

variable {A : Instance} {u : Atom} {L : List Atom} {i j k n : ℕ} {x : MWISR.Values}

lemma Ready.pushed (a : Ready A) (m : u ∈ A.V) (L : List Atom) :
    A.energy (u::L) + A.score L u = A.energy L := by
  have e : A.s.filter (fun i => i ∈ u) = u := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨rows_sub m h,h⟩⟩
  have q : A.score L u = ∑ i ∈ A.s, if i ∈ u then A.reward L i else 0 := by
    rw [← sum_filter,e]
    rfl
  rw [q,Instance.energy,Instance.energy,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [push_hits m]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,ite_eq_left h]
    exact reserve_step (a.need_pos hi)
  · simp [h]

lemma Ready.step (a : Ready A) (k : ℕ) :
    A.energy (A.visit (k+1)) + A.best (A.visit k) = A.energy (A.visit k) := by
  have h := a.pushed (a.chosen (A.visit k)) (A.visit k)
  rw [Instance.visit,Instance.best]
  split <;> omega

lemma Ready.initial (a : Ready A) : A.energy (A.visit 0) ≤ A.n^2 * 2^A.n := by
  have h (i : ℕ) (mi : i ∈ A.s) :
      reserve A.n (A.need i) (A.seen (A.visit 0) i) ≤ A.n*2^A.n := by
    have z : A.seen (A.visit 0) i = 0 := by simp [Instance.seen,Instance.visit]
    rw [z]
    exact (reserve_start _ _).trans (Nat.mul_le_mul_right _ (a.need_le mi))
  have s := sum_le_card_nsmul _ _ _ h
  rw [smul_eq_mul,← mul_assoc] at s
  rw [sq]
  exact s

lemma Ready.done (a : Ready A) (L : List Atom) :
    A.energy L = 0 ↔ ∀ i ∈ A.s, A.n*A.need i ≤ A.seen L i := by
  rw [Instance.energy,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  exact forall_congr' fun _ => forall_congr' fun m => reserve_zero (a.need_pos m)

lemma Ready.count (a : Ready A) (k : ℕ) :
    (∑ u ∈ A.V,(A.visit k).count u) = (A.visit k).length := by
  induction k with
  | zero => simp [Instance.visit]
  | succ k ih =>
    rw [Instance.visit]
    split
    · exact ih
    · simp only [List.count_cons,beq_iff_eq,sum_add_distrib,sum_ite_eq,
        ite_eq_left (a.chosen _),ih,List.length_cons]

lemma visit_length (A : Instance) (k : ℕ) : (A.visit k).length ≤ k := by
  induction k with
  | zero => simp [Instance.visit]
  | succ k ih =>
    rw [Instance.visit]
    split
    · omega
    · exact Nat.succ_le_succ ih

lemma steady (zero : A.energy (A.visit j) = 0) (le : j ≤ k) : A.visit k = A.visit j := by
  induction le with
  | refl => rfl
  | @step k _ ih =>
    rw [Instance.visit]
    rw [ih,ite_eq_left zero]

lemma Ready.fixed (a : Ready A) {B : ℕ} (p : 0 < B) (c : ∀ L, A.energy L ≤ B * A.best L)
    (b : B ≤ 4*A.n^2) :
    A.energy A.run = 0 ∧ A.run.length ≤ 3*A.n*B := by
  have e := blocks (F := fun k => A.energy (A.visit k)) (M := fun k => A.best (A.visit k))
    p a.step (fun k => c _) a.initial
  have l : 3*A.n*B ≤ 12*A.n^3 := by
    exact (Nat.mul_le_mul_left _ b).trans_eq (by ring)
  rw [Instance.run,steady e l]
  exact ⟨e,visit_length _ _⟩

lemma score_bound (L : List Atom) (m : u ∈ A.V) :
    A.score L u ≤ A.n * 2^A.n :=
  (sum_le_card_nsmul u (A.reward L) (2^A.n) (fun _ _ => priority_le _ _ _)).trans
    (Nat.mul_le_mul_right _ (card_le_card (rows_sub m)))

end Points

end GridMW
