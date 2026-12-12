module

public import Guillotine.ForestState

@[expose] public section

/-!
# Assigning a row to a signed cut

The near side acquires the new records on the opposite wall. The far side
acquires them on the starting wall, from which the previous records have
already disappeared. These facts suffice even when one side is empty or
the cutting line lies beyond all current rectangles.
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


def before (w : Wall) (p : ℝ) (U : Family) := U.filter fun a => (edge w a).r ≤ p

def after (w : Wall) (p : ℝ) (U : Family) := U.filter fun a => p ≤ (edge w a).l

def crossing (w : Wall) (p : ℝ) (U : Family) := U.filter fun a => (edge w a).Hit p

theorem before_split (w : Wall) (p : ℝ) (U : Family) :
    SplitAt (edge w) p (before w p U) (after w p U) :=
  ⟨fun _ m => (mem_filter.mp m).2,fun _ m => (mem_filter.mp m).2⟩

theorem first_before (w : Wall) (p : ℝ) (U : Family) :
    ∀ a ∈ crossing w p U, ∀ b ∈ before w p U,
      (edge (opp w) a).l < (edge (opp w) b).l := by
  intro a ha b hb
  rw [opp_left,opp_left]
  exact neg_lt_neg (lt_of_le_of_lt (mem_filter.mp hb).2 (mem_filter.mp ha).2.2)

theorem first_after (w : Wall) (p : ℝ) (U : Family) :
    ∀ a ∈ crossing w p U, ∀ b ∈ after w p U, (edge w a).l < (edge w b).l :=
  fun _ ha _ hb => (mem_filter.mp ha).2.1.trans_le (mem_filter.mp hb).2

theorem three_pieces (w : Wall) (p : ℝ) (U : Family) :
    U = crossing w p U ∪ (before w p U ∪ after w p U) := by
  apply Subset.antisymm _ (union_subset (filter_subset _ _)
    (union_subset (filter_subset _ _) (filter_subset _ _)))
  intro a ha
  by_cases e : (edge w a).r ≤ p
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,e⟩))
  by_cases f : p ≤ (edge w a).l
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,f⟩))
  exact mem_union_left _ (mem_filter.mpr ⟨ha,lt_of_not_ge f,lt_of_not_ge e⟩)

theorem collect (h : Board U M) (sm : U.card ≤ k) (e : M (opp w) = ∅)
    (old : ∀ a ∈ M w, (edge w a).r ≤ p)
    (l : Bundle k (before w p U) (put M (opp w) (crossing w p U)))
    (r : Bundle k (after w p U) (put M w (crossing w p U))) :
    Bundle k U M := by
  have cut := before_split w p U
  have both := Bundle.join cut l (r.far old cut.2)
  have t : crossing w p U ⊆ U := filter_subset _ _
  have line : ∃ t, ∀ a ∈ crossing w p U, (view (opp w).1 a).y.Hit t :=
    ⟨if w.2 then -p else p,fun a ha => edge_hit (mem_filter.mp ha).2⟩
  have done := both.wrap e (h.pack.sub t) ((card_le_card t).trans sm) line
  rwa [← three_pieces] at done

theorem Smaller.mono {n m : ℕ} (ih : Smaller k n) (e : m ≤ n) : Smaller k m :=
  fun V N f => ih V N (f.trans_le e)

theorem cut_far (h : Board U M) (sm : U.card ≤ k) (ih : Smaller k (fuel U M))
    (e : M (opp w) = ∅) (prog : (M w).Nonempty ∨ (crossing w p U).Nonempty) :
    Bundle k (after w p U) (put M w (crossing w p U)) := by
  have f := first_after w p U
  have u : after w p U ⊆ U := filter_subset _ _
  have a : crossing w p U ⊆ U := filter_subset _ _
  have m := fuel_assigned M u a f
  apply ih _ _ _ ((card_le_card u).trans sm) (h.assign u a f)
  · exact ⟨opp w,by rw [put_other (opp_ne w),e]⟩
  · rcases prog with g|g <;> have := card_pos.mpr g <;> omega

/-- With both parallel walls empty, split through any active rectangle. -/
theorem free_cut (h : Board U M) (sm : U.card ≤ k) (ih : Smaller k (fuel U M))
    (e : M (opp w) = ∅) (f : M w = ∅) (ne : U.Nonempty) :
    Bundle k U M := by
  obtain ⟨a,ha⟩ := ne
  let p := ((edge w a).l + (edge w a).r)/2
  have hit : (edge w a).Hit p := by
    unfold p Iv.Hit
    constructor <;> linarith [(edge w a).pos]
  have live : (crossing w p U).Nonempty := ⟨a,mem_filter.mpr ⟨ha,hit⟩⟩
  refine collect h sm e (p := p) (by simp [f]) ?_ (cut_far h sm ih e (Or.inr live))
  have g := first_before w p U
  have u : before w p U ⊆ U := filter_subset _ _
  have t : crossing w p U ⊆ U := filter_subset _ _
  have m := fuel_assigned M u t g
  have d := card_pos.mpr live
  exact ih _ _ (by omega) ((card_le_card u).trans sm) (h.assign u t g)
    ⟨w,by rw [put_other (ne_opp w),f]⟩

end ForestProof
end Guillotine
