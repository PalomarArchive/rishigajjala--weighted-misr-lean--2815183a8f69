module

public import Guillotine.ForestCuts

@[expose] public section

/-!
# Restoring an empty wall

Suppose an older record spans the cutting coordinate on the near side.
All remaining rectangles are strictly on one side or the other in the
transverse direction, allowing boundary contacts. On each side we can
forget the opposite transverse records. If such a record entered an
enclosing box, it would meet the spanning record in both coordinates.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace ForestProof
variable {k : ℕ} {d : Bool} {U V S T A B C D : Family} {a b q : Rect}
variable {w v z : Wall} {p t : ℝ}
variable {M N : Records}

/-- The spanning record enters the transverse span of the active family.
It suffices to test the two directed transverse coordinates. -/
def Visible (U : Family) (w : Wall) (a : Rect) : Prop :=
  ∀ v : Wall, v.1 ≠ w.1 → ∃ b ∈ U, (edge v a).l < (edge v b).r

/-- Each transverse opposite wall extends past the near edge of a. -/
def Beyond (M : Records) (w : Wall) (a : Rect) : Prop :=
  ∀ v : Wall, v.1 ≠ w.1 → ∀ b ∈ M (opp v), (edge v a).l < (edge v b).r

theorem Visible.beyond (vis : Visible U w a) (h : Board U M) (A : Family) :
    Beyond (put M (opp w) A) w a := by
  intro v e b hb
  have ne : opp v ≠ opp w := by
    intro k
    have m := congrArg Prod.fst k
    exact e m
  rw [put_other ne] at hb
  obtain ⟨c,hc,l⟩ := vis v e
  have r := h.wall (opp v) b hb c hc
  rw [opp_left,opp_left,neg_le_neg_iff] at r
  exact l.trans_le r

/-- If a record lies beyond the transverse span of all active rectangles,
none of their possible root boxes needs to remember it. -/
theorem invisible (h : Board U M) (sm : U.card ≤ k) (ih : Smaller k (fuel U M))
    (e : M (opp w) = ∅) (ha : a ∈ M w) (no : ¬ Visible U w a) :
    Bundle k U M := by
  unfold Visible at no
  push Not at no
  obtain ⟨v,_,vhigh⟩ := no
  let N := put M w ((M w).erase a)
  have t : ∀ z, N z ⊆ M z := by
    intro z
    by_cases x : z = w
    · subst z
      rw [show N w = (M w).erase a from put_same ..]
      exact erase_subset _ _
    · exact (show N z = M z from put_other x _ _).subset
  have drop : a ∉ N w := by simp [N]
  have vac : Vacant N := ⟨opp w,by simp [N,e]⟩
  apply forget h sm Subset.rfl ih t ha drop vac
  intro q tq z b hb miss
  by_cases d : z = w
  · subst z
    have ba : b = a := by
      by_contra ne
      exact miss (by simp [N,ne,hb])
    subst b
    exact apart_of_edge v (Or.inr (tq.high vhigh))
  exact (miss (by simpa [N,d] using hb)).elim

/-- A transverse record cannot enter a root on the near side of a. -/
theorem transverse_safe (h : Board U M) (ha : a ∈ M w) (endpoints : Beyond M w a)
    (d : v.1 ≠ w.1) (inside : (edge w q).Inside (edge w a))
    (low : (edge v q).r ≤ (edge v a).l) (hb : b ∈ M (opp v)) : b.Apart q := by
  have sep := h.cross w (opp v) d a ha b hb
  rcases edges_of_apart sep d with x|(y|y)
  · exact apart_of_edge w (x.sub inside).swap
  · exact apart_of_edge v (Or.inr (low.trans ((edge v a).pos.le.trans y)))
  exact (not_le_of_gt (endpoints v d b hb) y).elim

/-- Work on one side of the spanning rectangle. The original color of
the spanning rectangle is still protected by the transverse separation. -/
theorem clear_side (h : Board U M) (sm : U.card ≤ k) (ih : Smaller k (fuel U M))
    (ha : a ∈ M w) (endpoints : Beyond M w a) (d : v.1 ≠ w.1)
    (span : ∀ b ∈ U, (edge w b).Inside (edge w a)) :
    Bundle k (before v (edge v a).l U) M := by
  let V := before v (edge v a).l U
  let N := put (put M w ((M w).erase a)) (opp v) ∅
  have ne : opp v ≠ w := by
    intro k
    have m := congrArg Prod.fst k
    exact d m
  have t : ∀ z, N z ⊆ M z := by
    intro z
    by_cases x : z = opp v
    · subst z
      simp [N]
    by_cases y : z = w
    · subst z
      simpa [N,ne.symm] using erase_subset a (M w)
    simp [N,x,y]
  have drop : a ∉ N w := by simp [N,ne.symm]
  have vac : Vacant N := ⟨opp v,by simp [N]⟩
  have sub : V ⊆ U := filter_subset _ _
  apply forget h sm sub ih t ha drop vac
  intro q tq z b hb miss
  have low : (edge v q).r ≤ (edge v a).l := tq.high fun _ m => (mem_filter.mp m).2
  have incl : (edge w q).Inside (edge w a) := tq.inside fun _ m => span _ (sub m)
  by_cases x : z = opp v
  · subst z
    exact transverse_safe h ha endpoints d incl low hb
  by_cases y : z = w
  · subst z
    have ba : b = a := by
      by_contra m
      exact miss (by simp [N,x,m,hb])
    subst b
    exact apart_of_edge v (Or.inr low)
  exact (miss (by simpa [N,x,y] using hb)).elim

/-- Cleanly remove a spanning rectangle and recurse in the two remaining
pieces. The parent of these two pieces need not itself have an empty wall. -/
theorem restore_vacancy (h : Board U M) (sm : U.card ≤ k) (ih : Smaller k (fuel U M))
    (ha : a ∈ M w) (endpoints : Beyond M w a)
    (span : ∀ b ∈ U, (edge w b).Inside (edge w a)) : Bundle k U M := by
  let v := transverse w
  let L := before v (edge v a).l U
  let H := before (opp v) (edge (opp v) a).l U
  have d : v.1 ≠ w.1 := trans_axis _
  have top (b : Rect) : b ∈ H ↔ b ∈ U ∧ (edge v a).r ≤ (edge v b).l := by
    simp [H,before]
  have cover : L ∪ H = U := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro b hb
    have y := (edges_of_apart (h.clear w _ ha _ hb) d).resolve_left
      (span _ hb).meets.swap.near
    rcases y with y|y
    · exact mem_union_right _ ((top _).mpr ⟨hb,y⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,y⟩)
  have cut : SplitAt (edge v) (edge v a).l L H :=
    ⟨fun _ m => (mem_filter.mp m).2,fun _ m => (edge v a).pos.le.trans ((top _).mp m).2⟩
  have l := clear_side h sm ih ha endpoints d span
  have r := clear_side h sm ih ha endpoints (v := opp v) d span
  rw [← cover]
  exact Bundle.join cut l r

end ForestProof
end Guillotine
