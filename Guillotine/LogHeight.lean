module

public import GuillotineStatement
public import Guillotine.Results

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

/-- The ceiling recursion agrees with the base-two tower definition. -/
lemma logSteps_le {fuel n : ℕ} (h : n ≤ fuel) (t : ℕ) :
    logSteps fuel n ≤ t ↔ n ≤ tower t := by
  induction fuel generalizing t n with
  | zero => simp [logSteps,show n = 0 by omega]
  | succ k ih =>
    rw [logSteps]
    split
    next small =>
      have enough : 1 ≤ tower t := by
        cases t with
        | zero => exact le_rfl
        | succ j => exact Nat.one_le_two_pow
      exact iff_of_true (Nat.zero_le t) (small.trans enough)
    next big =>
      have drop : Nat.clog 2 n ≤ k :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (h.trans (Nat.lt_two_pow_self (n := k)))
      cases t with
      | zero => simp [tower,big]
      | succ t =>
        rw [Nat.succ_le_succ_iff,ih drop,Nat.clog_le_iff_le_pow (by decide),tower]

theorem logStar_le {n t : ℕ} : logStar n ≤ t ↔ n ≤ tower t :=
  logSteps_le (le_refl n) t

theorem height_logStar (n : ℕ) : Height n (logStar n) :=
  ⟨logStar_le.mp le_rfl,fun _ lt => Nat.lt_of_not_ge fun k => lt.not_ge (logStar_le.mpr k)⟩

lemma Height.eq {n t : ℕ} (p : Height n t) : t = logStar n :=
  le_antisymm (Nat.le_of_not_gt fun h => (p.2 _ h).not_ge (height_logStar n).1)
    (logStar_le.mpr p.1)

lemma value_best (S : Finset Rect) (w : Rect → ℝ) :
    value w (best S w) = guillOpt S w := by
  obtain ⟨sub,sep,mx⟩ := best_exact S w
  apply le_antisymm
  · exact le_sup' (value w) (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_powerset.mpr sub,sep⟩))
  apply sup'_le
  intro T h
  rcases mem_insert.mp h with rfl|v
  · exact mx _ (empty_subset _) Sep.empty
  · exact mx _ (mem_powerset.mp (mem_filter.mp v).1) (mem_filter.mp v).2

lemma opt_one {S : Finset Rect} (p : Packing S) : opt S (fun _ => 1) = S.card := by
  have e (T : Finset Rect) : value (fun _ => 1) T = (T.card:ℝ) := by simp [value]
  apply le_antisymm
  · apply sup'_le
    intro T h
    rw [e]
    apply Nat.cast_le.mpr
    apply card_le_card
    rcases mem_insert.mp h with rfl | y
    · exact empty_subset _
    · exact mem_powerset.mp (mem_filter.mp y).1
  · exact le_sup'_of_le _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.refl S),p⟩)) (e _).symm.le

end Guillotine
