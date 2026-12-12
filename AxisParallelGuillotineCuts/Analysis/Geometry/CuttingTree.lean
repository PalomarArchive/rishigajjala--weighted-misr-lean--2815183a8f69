module

public import Std

@[expose] public section

/-!
The separator used in the staircase counting argument. Coordinates can belong
to any linearly ordered type. A cutting tree describes only saved rectangles.
The inequalities are weak at a cut because rectangles may touch its boundary.
-/
namespace AxisParallelGuillotineCuts.Guillotine
variable {α : Type} [LE α] [LT α]

structure Rect (α : Type) [LT α] where
  left : α
  right : α
  bot : α
  top : α
  width_pos : left < right
  height_pos : bot < top

abbrev Family (α : Type) [LT α] := Rect α → Prop

/-- Leaves contain at most one rectangle. Children lie in opposite closed halfspaces. -/
inductive Slicable : Family α → Prop
  | leaf (S : Family α) (one : ∀ A B, S A → S B → A = B) : Slicable S
  | vert {L R : Family α} (x : α)
      (lo : ∀ Q, L Q → Q.right ≤ x) (hi : ∀ Q, R Q → x ≤ Q.left)
      (left : Slicable L) (right : Slicable R) : Slicable (fun Q => L Q ∨ R Q)
  | horiz {L R : Family α} (y : α)
      (lo : ∀ Q, L Q → Q.top ≤ y) (hi : ∀ Q, R Q → y ≤ Q.bot)
      (lower : Slicable L) (upper : Slicable R) : Slicable (fun Q => L Q ∨ R Q)

def MeetsHeight (Q : Rect α) (y : α) : Prop := Q.bot < y ∧ y < Q.top

end AxisParallelGuillotineCuts.Guillotine
