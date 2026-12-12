module

public import AxisParallelGuillotineCuts.Analysis.Geometry.CuttingTree

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
variable {α : Type} [LE α] [LT α]
variable [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

/--
If saved rectangles A (left) and B (right) meet the same height in their
interiors, there is a vertical separator between them. No saved Q whose
vertical projection is contained in [B.bot, A.top] straddles that separator.
-/
theorem forced_separator {S : Family α} (tree : Slicable S) (A B : Rect α) (z : α)
    (ha : S A) (hb : S B) (haz : MeetsHeight A z) (hbz : MeetsHeight B z)
    (ord : A.right ≤ B.left) :
    ∃ c : α, A.right ≤ c ∧ c ≤ B.left ∧
      ∀ Q, S Q → B.bot ≤ Q.bot → Q.top ≤ A.top → Q.right ≤ c ∨ c ≤ Q.left := by
  induction tree with
  | leaf S one =>
      have eq := one A B ha hb
      subst B
      exact (Std.not_le_of_gt A.width_pos ord).elim
  | @vert L R x lo hi left right ihl ihr =>
      rcases ha with al | ar <;> rcases hb with bl | br
      · obtain ⟨c, ac, cb, ok⟩ := ihl al bl
        refine ⟨c, ac, cb, ?_⟩
        intro Q hQ qbot qtop
        rcases hQ with ql | qr
        · exact ok Q ql qbot qtop
        · exact Or.inr (Std.le_trans cb (Std.le_trans (Std.le_of_lt B.width_pos)
            (Std.le_trans (lo B bl) (hi Q qr))))
      · refine ⟨x, lo A al, hi B br, ?_⟩
        intro Q hQ _ _
        exact hQ.elim (fun h => Or.inl (lo Q h)) (fun h => Or.inr (hi Q h))
      · exact (Std.not_le_of_gt A.width_pos (Std.le_trans ord
          (Std.le_trans (Std.le_of_lt B.width_pos) (Std.le_trans (lo B bl) (hi A ar))))).elim
      · obtain ⟨c, ac, cb, ok⟩ := ihr ar br
        refine ⟨c, ac, cb, ?_⟩
        intro Q hQ qbot qtop
        rcases hQ with ql | qr
        · exact Or.inl (Std.le_trans (lo Q ql) (Std.le_trans (hi A ar)
            (Std.le_trans (Std.le_of_lt A.width_pos) ac)))
        · exact ok Q qr qbot qtop
  | @horiz L R y lo hi lower upper ihl ihr =>
      rcases ha with al | ar <;> rcases hb with bl | br
      · obtain ⟨c, ac, cb, ok⟩ := ihl al bl
        refine ⟨c, ac, cb, ?_⟩
        intro Q hQ qbot qtop
        rcases hQ with ql | qr
        · exact ok Q ql qbot qtop
        · exact (Std.not_le_of_gt Q.height_pos
            (Std.le_trans qtop (Std.le_trans (lo A al) (hi Q qr)))).elim
      · exact (Std.not_le_of_gt haz.2 (Std.le_trans (lo A al)
          (Std.le_trans (hi B br) (Std.le_of_lt hbz.1)))).elim
      · exact (Std.not_le_of_gt hbz.2 (Std.le_trans (lo B bl)
          (Std.le_trans (hi A ar) (Std.le_of_lt haz.1)))).elim
      · obtain ⟨c, ac, cb, ok⟩ := ihr ar br
        refine ⟨c, ac, cb, ?_⟩
        intro Q hQ qbot qtop
        rcases hQ with ql | qr
        · exact (Std.not_le_of_gt Q.height_pos
            (Std.le_trans (lo Q ql) (Std.le_trans (hi B br) qbot))).elim
        · exact ok Q qr qbot qtop

end AxisParallelGuillotineCuts.Guillotine
