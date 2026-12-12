module

public import Guillotine.DPGrid

@[expose] public section

/-!
# Full cuts and moving a separating coordinate to the grid

For two nonempty groups, the farthest upper endpoint in the first
group is an internal cutting coordinate. This statement does not
require that the original separating coordinate be on the grid.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace GridDP
variable {S T U V : Family} {w : Weights} {q : Box} {c : Cut} {a : Rect} {d : Bool}


theorem fits_low (hc : c ∈ cuts S q) :
    a ∈ allowed S (low q c) ↔ a ∈ allowed S q ∧ (proj c.1 a).r ≤ c.2 := by
  simp only [mem_allowed]
  constructor
  · rintro ⟨m,h⟩
    have f := h c.1
    simp only [low,ite_true] at f
    refine ⟨⟨m,?_⟩,f.2⟩
    intro d
    by_cases e : d = c.1
    · subst d
      exact ⟨f.1,f.2.trans (mem_cuts.mp hc).2.2.le⟩
    simpa only [low,ite_eq_right e] using h d
  · rintro ⟨⟨m,h⟩,f⟩
    refine ⟨m,?_⟩
    intro d
    by_cases e : d = c.1
    · subst d
      simp only [low,ite_true]
      exact ⟨(h _).1,f⟩
    simpa only [low,ite_eq_right e] using h d

theorem fits_high (hc : c ∈ cuts S q) :
    a ∈ allowed S (high q c) ↔ a ∈ allowed S q ∧ c.2 ≤ (proj c.1 a).l := by
  simp only [mem_allowed]
  constructor
  · rintro ⟨m,h⟩
    have f := h c.1
    simp only [high,ite_true] at f
    refine ⟨⟨m,?_⟩,f.1⟩
    intro d
    by_cases e : d = c.1
    · subst d
      exact ⟨(mem_cuts.mp hc).2.1.le.trans f.1,f.2⟩
    simpa only [high,ite_eq_right e] using h d
  · rintro ⟨⟨m,h⟩,f⟩
    refine ⟨m,?_⟩
    intro d
    by_cases e : d = c.1
    · subst d
      simp only [high,ite_true]
      exact ⟨f,(h _).2⟩
    simpa only [high,ite_eq_right e] using h d

theorem child_split (hc : c ∈ cuts S q)
    (u : U ⊆ allowed S (low q c)) (v : V ⊆ allowed S (high q c)) :
    SplitAt (proj c.1) c.2 U V :=
  ⟨fun _ h => ((fits_low hc).mp (u h)).2,fun _ h => ((fits_high hc).mp (v h)).2⟩

theorem cut_disjoint {t : ℝ} (h : SplitAt (proj d) t U V) : Disjoint U V := by
  apply disjoint_left.mpr
  intro a x y
  exact not_lt_of_ge ((h.1 a x).trans (h.2 a y)) (proj d a).pos

theorem combine (hc : c ∈ cuts S q)
    (u : U ⊆ allowed S (low q c)) (v : V ⊆ allowed S (high q c))
    (l : Sep U) (r : Sep V) :
    (U ∪ V) ⊆ allowed S q ∧ Sep (U ∪ V) := by
  refine ⟨union_subset (fun _ h => ((fits_low hc).mp (u h)).1)
    (fun _ h => ((fits_high hc).mp (v h)).1),?_⟩
  have e := child_split hc u v
  cases hd : c.1 <;> rw [hd] at e
  · exact Sep.horizontal _ e l r
  · exact Sep.vertical _ e l r

theorem snap (d : Bool) {t : ℝ} (left : U.Nonempty) (right : V.Nonempty)
    (cut : SplitAt (proj d) t U V) (u : U ⊆ allowed S q) (v : V ⊆ allowed S q) :
    ∃ c ∈ cuts S q, U ⊆ allowed S (low q c) ∧ V ⊆ allowed S (high q c) := by
  obtain ⟨a,ha,maximal⟩ := U.exists_max_image (fun a => (proj d a).r) left
  obtain ⟨b,hb⟩ := right
  have m := mem_allowed.mp (u ha)
  have n := mem_allowed.mp (v hb)
  let c : Cut := (d,(proj d a).r)
  have hc : c ∈ cuts S q := by
    apply mem_cuts.mpr
    refine ⟨ends_right m.1 d,(m.2 d).1.trans_lt (proj d a).pos,?_⟩
    exact ((cut.1 _ ha).trans (cut.2 _ hb)).trans_lt ((proj d b).pos.trans_le (n.2 d).2)
  exact ⟨c,hc,fun _ e => (fits_low hc).mpr ⟨u e,maximal _ e⟩,
    fun _ e => (fits_high hc).mpr ⟨v e,(cut.1 _ ha).trans (cut.2 _ e)⟩⟩

end GridDP
end Guillotine
