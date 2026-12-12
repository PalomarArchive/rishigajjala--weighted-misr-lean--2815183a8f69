module

public import GuillotineStatement
public import Guillotine.Geometry
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The endpoint grid

A box contains two endpoints for each of the two axes. The grid lists
only boxes with positive width and height. The level of a box is the
number of grid lines passing through its interior. A single cut strictly
decreases this parameter on both sides.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace GridDP

abbrev Family := Finset Rect
abbrev Box := Bool → ℝ × ℝ
abbrev Cut := Bool × ℝ
abbrev Weights := Rect → ℝ

variable {S T U V : Family} {w : Weights} {q : Box} {c : Cut} {a : Rect} {d : Bool}

/-- True denotes the x projection and hence a vertical cut. -/
def proj (d : Bool) (a : Rect) : Iv := if d then a.x else a.y

def ends (S : Family) (d : Bool) : Finset ℝ :=
  (S.image fun a => (proj d a).l) ∪ (S.image fun a => (proj d a).r)

def intervals (S : Family) (d : Bool) : Finset (ℝ × ℝ) :=
  ((ends S d) ×ˢ (ends S d)).filter fun J => J.1 < J.2

def grid (S : Family) : Finset Box := Fintype.piFinset (intervals S)

def root (S : Family) : Box := fun d =>
  if h : (ends S d).Nonempty then ((ends S d).min' h,(ends S d).max' h) else (0,0)

def Fits (q : Box) (a : Rect) : Prop :=
  ∀ d, (q d).1 ≤ (proj d a).l ∧ (proj d a).r ≤ (q d).2

def allowed (S : Family) (q : Box) : Family := S.filter (Fits q)

def lines (S : Family) : Finset Cut :=
  univ.biUnion fun d => (ends S d).image (fun t => (d,t))

def cuts (S : Family) (q : Box) : Finset Cut :=
  (lines S).filter fun c => (q c.1).1 < c.2 ∧ c.2 < (q c.1).2

def level (S : Family) (q : Box) := (cuts S q).card

def low (q : Box) (c : Cut) : Box := fun d =>
  if d = c.1 then ((q d).1,c.2) else q d

def high (q : Box) (c : Cut) : Box := fun d =>
  if d = c.1 then (c.2,(q d).2) else q d

theorem ends_left (ha : a ∈ S) (d : Bool) : (proj d a).l ∈ ends S d :=
  mem_union_left _ (mem_image_of_mem _ ha)

theorem ends_right (ha : a ∈ S) (d : Bool) : (proj d a).r ∈ ends S d :=
  mem_union_right _ (mem_image_of_mem _ ha)

theorem mem_grid : q ∈ grid S ↔
    ∀ d, ((q d).1 ∈ ends S d ∧ (q d).2 ∈ ends S d) ∧ (q d).1 < (q d).2 := by
  simp only [grid,Fintype.mem_piFinset,intervals,mem_filter,mem_product]

theorem mem_allowed : a ∈ allowed S q ↔ a ∈ S ∧ Fits q a := mem_filter

theorem root_fits (ha : a ∈ S) : Fits (root S) a := by
  intro d
  have h : (ends S d).Nonempty := ⟨_,ends_left ha d⟩
  simp only [root,dite_eq_left h]
  exact ⟨min'_le _ _ (ends_left ha d),le_max' _ _ (ends_right ha d)⟩

theorem root_mem (h : S.Nonempty) : root S ∈ grid S := by
  obtain ⟨a,ha⟩ := h
  apply mem_grid.mpr
  intro d
  have e : (ends S d).Nonempty := ⟨_,ends_left ha d⟩
  have ht := root_fits ha d
  refine ⟨?_,(ht.1.trans_lt (proj d a).pos).trans_le ht.2⟩
  simp only [root,dite_eq_left e]
  exact ⟨min'_mem _ _,max'_mem _ _⟩

theorem mem_lines : c ∈ lines S ↔ c.2 ∈ ends S c.1 := by
  constructor
  · intro h
    obtain ⟨d,_,e⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    exact ht
  · intro h
    exact mem_biUnion.mpr ⟨c.1,mem_univ _,mem_image.mpr ⟨c.2,h,rfl⟩⟩

theorem mem_cuts : c ∈ cuts S q ↔
    c.2 ∈ ends S c.1 ∧ (q c.1).1 < c.2 ∧ c.2 < (q c.1).2 :=
  mem_filter.trans (and_congr_left' mem_lines)

theorem child_grid (hq : q ∈ grid S) (hc : c ∈ cuts S q) :
    low q c ∈ grid S ∧ high q c ∈ grid S := by
  obtain ⟨e,l,r⟩ := mem_cuts.mp hc
  rw [mem_grid,mem_grid]
  constructor
  · intro d
    by_cases h : d = c.1
    · subst d
      simp only [low,ite_true]
      exact ⟨⟨(mem_grid.mp hq _).1.1,e⟩,l⟩
    simp only [low,ite_eq_right h]
    exact mem_grid.mp hq _
  · intro d
    by_cases h : d = c.1
    · subst d
      simp only [high,ite_true]
      exact ⟨⟨e,(mem_grid.mp hq _).1.2⟩,r⟩
    simp only [high,ite_eq_right h]
    exact mem_grid.mp hq _

theorem child_level (hc : c ∈ cuts S q) :
    level S (low q c) < level S q ∧ level S (high q c) < level S q := by
  obtain ⟨_,l,r⟩ := mem_cuts.mp hc
  constructor
  · apply card_lt_card
    refine ⟨?_,fun h => ?_⟩
    · intro k hk
      obtain ⟨m,p,t⟩ := mem_cuts.mp hk
      apply mem_cuts.mpr
      by_cases e : k.1 = c.1
      · simp only [low,e,ite_true] at p t ⊢
        exact ⟨e ▸ m,p,t.trans r⟩
      simp only [low,ite_eq_right e] at p t
      exact ⟨m,p,t⟩
    · have v := (mem_cuts.mp (h hc)).2.2
      simp [low] at v
  · apply card_lt_card
    refine ⟨?_,fun h => ?_⟩
    · intro k hk
      obtain ⟨m,p,t⟩ := mem_cuts.mp hk
      apply mem_cuts.mpr
      by_cases e : k.1 = c.1
      · simp only [high,e,ite_true] at p t ⊢
        exact ⟨e ▸ m,l.trans p,t⟩
      simp only [high,ite_eq_right e] at p t
      exact ⟨m,p,t⟩
    · have v := (mem_cuts.mp (h hc)).2.1
      simp [high] at v

theorem ends_card (S : Family) (d : Bool) : (ends S d).card ≤ 2*S.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem grid_card (S : Family) : (grid S).card ≤ (2*S.card)^4 := by
  rw [grid,Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : Bool, (2*S.card)^2 := by
      apply prod_le_prod
      intro d _
      apply (card_filter_le _ _).trans
      rw [card_product,pow_two]
      exact Nat.mul_le_mul (ends_card S d) (ends_card S d)
    _ = _ := by
      rw [prod_const,card_univ,Fintype.card_bool,← pow_mul]

theorem lines_card (S : Family) : (lines S).card ≤ 4*S.card := by
  calc
    _ ≤ ∑ d : Bool, ((ends S d).image fun t => (d,t)).card := card_biUnion_le
    _ ≤ ∑ _ : Bool, 2*S.card := sum_le_sum fun d _ => card_image_le.trans (ends_card S d)
    _ = _ := by simp [← mul_assoc]

theorem cuts_card (S : Family) (q : Box) : (cuts S q).card ≤ 4*S.card :=
  (card_filter_le _ _).trans (lines_card S)

end GridDP
end Guillotine
