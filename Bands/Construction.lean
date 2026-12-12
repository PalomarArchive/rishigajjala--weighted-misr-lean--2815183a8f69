module

public import Bands.Median

@[expose] public section

/-! The recursive construction. Vertical peels spend an x endpoint,
horizontal subdivisions spend a level, and median steps spend one test.
Any one of these gives strict decrease of the same natural-number fuel. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {B : Problem} {P : Box} {t n : ℕ}

lemma recursion (v : Valid B) (ih : Smaller B n) (le : fuel B t P ≤ n)
    (s : Site B P) (room : Room B P t) : Built B P t := by
  by_cases lab : (live B P).Nonempty
  · by_cases x : Stab B.ax P.X
    · by_cases y : Stab B.ay P.Y
      · by_cases occupied : ∃ i, Active B P i
        · by_cases cy : ClearY B P
          · by_cases cx : ClearX B P
            · obtain ⟨i,hi⟩ := occupied
              have ne := corner_exists cx cy hi
              cases t with
              | zero => exact (Nat.not_lt_zero _ (room.spare ne)).elim
              | succ _ => exact median_step v ih le s room y cx cy ne
            · unfold ClearX at cx
              push Not at cx
              obtain ⟨k,hk,full⟩ := cx
              obtain ⟨d,hd⟩ := y_exists hk (cy k hk)
              exact horizontal v ih le s room.weaken y cy (card_pos.mpr ⟨_,hd⟩)
                (Evidence.full v hk full)
          · unfold ClearY at cy
            push Not at cy
            obtain ⟨k,hk,full⟩ := cy
            exact peel v ih le s room lab (k := k) ⟨hk,full⟩
        · exact reservePlan ⟨s.fit,s.grid v,s.band,⟨x,y⟩,
            fun i hi m => occupied ⟨i,hi,m⟩,s.walls⟩ t
      · exact omittedPlan (.inr y) _ _ (charge_pos _ _ _)
    · exact omittedPlan (.inl x) _ _ (charge_pos _ _ _)
  · exact emptyPlan lab _ _ _

lemma all_smaller (v : Valid B) (n : ℕ) : Smaller B n := by
  induction n with
  | zero => exact fun _ _ lt => (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro P t hn s h
    exact recursion v ih (Nat.le_of_lt_succ hn) s h

lemma constructed (v : Valid B) :
    Makes B B.Q (2*B.D) B.D (B.heavy.card * B.D^4) := by
  have p := all_smaller v (fuel B (2*B.D) B.Q + 1) _ _
    (Nat.lt_succ_self _) v.root v.room_root
  exact p.weaken le_rfl (v.root.rank_le v) (charge_root v)

end Bands
