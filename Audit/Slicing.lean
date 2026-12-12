module

public import Audit.Encode
public import Guillotine.LogBound

@[expose] public section

/-!
# Slicing conventions
Nonempty child witnesses, disjoint labels, and whole child rectangles
are explicit. No inference about preservation of a tied cut is needed.
-/
noncomputable section
namespace Article
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false

variable {F : Family} {c : Convention} {A U V : Labels} {r : Rule}

theorem Slices.weaken (t : Slices r F A) : Slices boundary F A := by
  induction t with
  | leaf h => exact .leaf h
  | cut d u v dis sep _ _ l k =>
    refine .cut d u v dis ?_ l k
    intro i a j b
    cases r with
    | gap => exact (sep i a j b).le
    | boundary => exact sep i a j b

/-- Empty cuts can be suppressed, with no change to the label set. -/
lemma join (d : Bool) (l : Slices r F U) (k : Slices r F V) (dis : Disjoint U V)
    (sep : ∀ i ∈ U, ∀ j ∈ V, before r (endAt d (F.box i)) (startAt d (F.box j))) :
    Slices r F (U ∪ V) := by
  rcases U.eq_empty_or_nonempty with e|u
  · rw [e,empty_union]; exact k
  rcases V.eq_empty_or_nonempty with e|v
  · rw [e,union_empty]; exact l
  exact .cut d u v dis sep l k

lemma to_strict (v : Valid c F) (m : A ⊆ F.ids) (t : Slices (policy c) F A) :
    Guillotine.ClosedSep (encode c F) A := by
  induction t with
  | leaf h => exact .leaf h
  | @cut U V d _ _ _ sep _ _ a b =>
    have u : U ⊆ F.ids := subset_union_left.trans m
    have k : V ⊆ F.ids := subset_union_right.trans m
    refine Guillotine.ClosedSep.join d (a u) (b k) ?_
    exact fun i hi j hj => (axis_iff v (u hi) (k hj) d).mpr (sep i hi j hj)

lemma of_strict (v : Valid c F) (m : A ⊆ F.ids) (t : Guillotine.ClosedSep (encode c F) A) :
    Slices (policy c) F A := by
  induction t with
  | leaf h => exact .leaf h
  | @split U V d _ line _ _ a b =>
    have u : U ⊆ F.ids := subset_union_left.trans m
    have k : V ⊆ F.ids := subset_union_right.trans m
    refine join d (a u) (b k) (disjoint_left.mpr ?_) ?_
    · intro i hi hj
      exact ((line.1 i hi).trans (line.2 i hj)).not_ge
        (Guillotine.closedAxis (encode c F) d i).good
    · exact fun i hi j hj => (axis_iff v (u hi) (k hj) d).mp
        ((line.1 i hi).trans (line.2 j hj))

/-- Ordinary program. For interior conflicts, first move starts and
ends inward on the rank grid. For closed conflicts use strict cuts. -/
def dp : Solver := fun c F w => Guillotine.closedBest F.ids (encode c F) (extend w)

theorem exact_policy : ExactDP dp := by
  intro c F v w _
  obtain ⟨a,t,b⟩ := Guillotine.closedBestCertified F.ids (encode c F) (extend w)
  have p := (packed_iff v).mp a
  have h := of_strict v p.1 t
  obtain ⟨A,q,g,e⟩ := attain_optg c (policy c) F w
  refine ⟨p,h,le_antisymm (le_optg p h w) ?_⟩
  rw [e]
  exact b A q.1 (to_strict v q.1 g)

/-- With no end of one rectangle equal to a different rectangle's
start on that axis, both notions of cut give the same optimum. -/
def NoContactTies (F : Family) : Prop :=
  ∀ i ∈ F.ids, ∀ j ∈ F.ids, i ≠ j → ∀ d, endAt d (F.box i) ≠ startAt d (F.box j)

theorem Slices.tighten (no : NoContactTies F) (m : A ⊆ F.ids) (t : Slices boundary F A) :
    Slices gap F A := by
  induction t with
  | leaf a => exact .leaf a
  | @cut U V d u k dis bounds _ _ a b =>
    have h : U ⊆ F.ids := subset_union_left.trans m
    have l : V ⊆ F.ids := subset_union_right.trans m
    refine .cut d u k dis ?_ (a h) (b l)
    intro i hi j hj
    have ne : i ≠ j := by
      rintro rfl
      exact disjoint_left.mp dis hi hj
    exact lt_of_le_of_ne (bounds i hi j hj) (no i (h hi) j (l hj) ne d)

theorem optimum_order (c : Convention) (F : Family) (w : Weights F) :
    OPTg c gap F w ≤ OPTg c boundary F w ∧ OPTg c boundary F w ≤ OPT c F w := by
  obtain ⟨A,p,g,e⟩ := attain_optg c gap F w
  obtain ⟨B,q,b,t⟩ := attain_optg c boundary F w
  exact ⟨e.trans_le (le_optg p g.weaken w),t.trans_le (le_opt q w)⟩

theorem exact_untied (no : NoContactTies F) (c : Convention) (w : Weights F) :
    OPTg c gap F w = OPTg c boundary F w := by
  obtain ⟨A,p,t,e⟩ := attain_optg c boundary F w
  exact le_antisymm (optimum_order c F w).1
    (e.trans_le (le_optg p (t.tighten no p.1) w))

/-- The size of an arbitrary comparison packing suffices. The target
here allows cuts along sides even when boundary contacts are conflicts. -/
theorem upper (L : ℕ → ℕ) (eq : L = Guillotine.logStar) :
    ∃ C : ℕ, 0 < C ∧ ∀ c F, Valid c F → ∀ w : Weights F, Nonnegative w →
      (∀ P, Packing c F P →
        weight w P ≤ ↑(C * (1 + L P.card)) * OPTg c boundary F w) ∧
      (0 < OPT c F w → 0 < OPTg c boundary F w ∧
        OPT c F w / OPTg c boundary F w ≤ ↑(C * (1 + L F.ids.card))) := by
  subst L
  obtain ⟨C,h,k⟩ := Guillotine.closedLogStar
  refine ⟨C,h,?_⟩
  intro c F v w hw
  obtain ⟨_,_,a⟩ := k F.ids (encode c F) (extend w) (weights_nonneg hw)
  obtain ⟨p,t,_⟩ := exact_policy c F v w hw
  have g := le_optg p t.weaken w
  have est (P) (q : Packing c F P) :
      weight w P ≤ ↑(C * (1 + Guillotine.logStar P.card)) * OPTg c boundary F w :=
    (a P ((packed_iff v).mpr q)).trans (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
  refine ⟨est,?_⟩
  intro pos
  obtain ⟨A,q,e⟩ := attain_opt c F w
  have r := e.trans_le (est A q)
  have pg := pos_of_mul_pos_right (pos.trans_le r) (Nat.cast_nonneg _)
  have l : Guillotine.logStar A.card ≤ Guillotine.logStar F.ids.card :=
    Guillotine.logStar_le.mpr ((card_le_card q.1).trans (Guillotine.logStar_le.mp le_rfl))
  exact ⟨pg,(div_le_iff₀ pg).mpr (r.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_left C (Nat.add_le_add_left l 1))) pg.le))⟩

end Article
