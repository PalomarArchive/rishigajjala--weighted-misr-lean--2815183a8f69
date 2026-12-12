module

public import Guillotine.Interface
public import Guillotine.ForestRestore

@[expose] public section

/-!
# Four forests of horizontal or vertical rows

The induction permits arbitrary earlier records at the walls. With the
far wall empty, cut at the farthest endpoint of an old record at the
near wall. On the near side the record spans the piece, so cutting at
its two transverse sides restores a vacancy. The root instance has no
records and hence satisfies the invariant for every packing.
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


theorem occupied_cut (h : Board U M) (sm : U.card ≤ k) (ih : Smaller k (fuel U M))
    (e : M (opp w) = ∅) (live : (M w).Nonempty) : Bundle k U M := by
  obtain ⟨a,ha,right⟩ := (M w).exists_max_image (fun b => (edge w b).r) live
  by_cases vis : Visible U w a
  · let p := (edge w a).r
    let V := before w p U
    let A := crossing w p U
    let N := put M (opp w) A
    have u : V ⊆ U := filter_subset _ _
    have t : A ⊆ U := filter_subset _ _
    have g : Board V N := h.assign u t (first_before w p U)
    have n : fuel V N ≤ fuel U M := by
      have hcount : fuel V N + A.card + (M (opp w)).card ≤ fuel U M :=
        fuel_assigned M u t (first_before w p U)
      omega
    have aN : a ∈ N w := by simpa [N] using ha
    have span : ∀ b ∈ V, (edge w b).Inside (edge w a) :=
      fun b hb => ⟨h.wall w a ha b (u hb),(mem_filter.mp hb).2⟩
    have l := restore_vacancy g ((card_le_card u).trans sm) (ih.mono n)
      aN (vis.beyond h A) span
    exact collect h sm e right l (cut_far h sm ih e (Or.inl live))
  · exact invisible h sm ih e ha vis

theorem build (k n : ℕ) : Smaller k n := by
  induction n with
  | zero =>
    intro U M f
    exact (Nat.not_lt_zero _ f).elim
  | succ n ih =>
    intro U M f sm h vac
    have recStep := ih.mono (Nat.le_of_lt_succ f)
    obtain ⟨z,hz⟩ := vac
    have empty : M (opp (opp z)) = ∅ := by simpa
    rcases U.eq_empty_or_nonempty with u|u
    · subst U
      exact Bundle.empty _ _
    rcases (M (opp z)).eq_empty_or_nonempty with g|g
    · exact free_cut h sm recStep empty g u
    exact occupied_cut h sm recStep empty g

theorem start (U : Family) (h : Packing U) : Bundle U.card U (fun _ => ∅) := by
  have board : Board U (fun _ => ∅) := ⟨h,by simp,by simp,by simp⟩
  exact build U.card (fuel U (fun _ => ∅)+1) U _ (Nat.lt_succ_self _) le_rfl board
    ⟨(false,false),rfl⟩

end ForestProof

theorem forests : ForestTheorem := fun S h => (ForestProof.start S h).finish

end Guillotine
