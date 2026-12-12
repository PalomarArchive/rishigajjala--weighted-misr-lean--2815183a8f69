module

public import Guillotine.DPTable

@[expose] public section

/-!
# Validity and exact optimality

Validity follows by the level of the grid box. Optimality follows by
the slicing-tree witness of the competing family. Empty sides of a cut
are suppressed, and every genuine split can be moved to a grid line.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace GridDP
variable {S T U V : Family} {w : Weights} {q : Box} {c : Cut} {a : Rect} {d : Bool}


theorem valid_level (S : Family) (w : Weights) (n : ℕ) :
    ∀ q ∈ grid S, level S q < n →
      answer S w q ⊆ allowed S q ∧ Sep (answer S w q) := by
  induction n with
  | zero =>
    intro q _ f
    exact (Nat.not_lt_zero _ f).elim
  | succ n ih =>
    intro q hq f
    rcases mem_insert.mp (answer_mem w hq) with h|h
    · rw [h]
      exact ⟨empty_subset _,Sep.empty⟩
    rcases mem_union.mp h with h|h
    · obtain ⟨a,ha,e⟩ := mem_image.mp h
      rw [← e]
      exact ⟨singleton_subset_iff.mpr ha,Sep.single a⟩
    obtain ⟨c,hc,e⟩ := mem_image.mp h
    obtain ⟨x,y⟩ := child_grid hq hc
    obtain ⟨l,r⟩ := child_level hc
    obtain ⟨ls,lp⟩ := ih _ x (l.trans_le (Nat.le_of_lt_succ f))
    obtain ⟨rs,rp⟩ := ih _ y (r.trans_le (Nat.le_of_lt_succ f))
    rw [← e]
    exact combine hc ls rs lp rp

theorem answer_valid (w : Weights) (hq : q ∈ grid S) :
    answer S w q ⊆ allowed S q ∧ Sep (answer S w q) :=
  valid_level S w _ q hq (full_level _ _)

def Competes (S : Family) (w : Weights) (T : Family) : Prop :=
  ∀ q ∈ grid S, T ⊆ allowed S q →
    (∑ a ∈ T, w a) ≤ ∑ a ∈ answer S w q, w a

theorem compete_join (d : Bool) {t : ℝ} (cut : SplitAt (proj d) t U V)
    (l : Competes S w U) (r : Competes S w V) : Competes S w (U ∪ V) := by
  rcases U.eq_empty_or_nonempty with u|u
  · rw [u,empty_union]
    exact r
  rcases V.eq_empty_or_nonempty with v|v
  · rw [v,union_empty]
    exact l
  intro q hq both
  obtain ⟨c,hc,ul,vr⟩ := snap d u v cut (subset_union_left.trans both)
    (subset_union_right.trans both)
  obtain ⟨hl,hr⟩ := child_grid hq hc
  have x := l _ hl ul
  have y := r _ hr vr
  have split := child_split hc (answer_valid w hl).1 (answer_valid w hr).1
  apply le_trans _ (answer_max hq (pair_mem (table S w) hc))
  change (∑ a ∈ U ∪ V, w a) ≤ ∑ a ∈ answer S w (low q c) ∪ answer S w (high q c), w a
  rw [sum_union (cut_disjoint cut),sum_union (cut_disjoint split)]
  exact add_le_add x y

theorem optimal (S : Family) (w : Weights) (h : Sep T) : Competes S w T := by
  induction h with
  | @leaf T sm =>
    intro q hq sub
    apply answer_max hq
    rcases T.eq_empty_or_nonempty with e|e
    · rw [e]
      exact empty_mem ..
    obtain ⟨a,ha⟩ := e
    have eq : T = {a} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ha)
      exact fun b hb => mem_singleton.mpr (card_le_one.mp sm _ hb _ ha)
    rw [eq]
    exact single_mem _ (sub ha)
  | vertical _ cut _ _ l r => exact compete_join true cut l r
  | horizontal _ cut _ _ l r => exact compete_join false cut l r

theorem root_allowed (S : Family) : allowed S (root S) = S := by
  refine Subset.antisymm (filter_subset _ _) ?_
  exact fun _ ha => mem_allowed.mpr ⟨ha,root_fits ha⟩

theorem root_empty (w : Weights) : answer ∅ w (root ∅) = ∅ := by
  have h : table ∅ w = ∅ := by
    have c := table_card ∅ w
    simpa using c
  simp [answer,read,h]

end GridDP
end Guillotine
