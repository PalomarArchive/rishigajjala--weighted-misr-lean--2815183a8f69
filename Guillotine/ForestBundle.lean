module

public import Guillotine.ForestGrove

@[expose] public section

/-!
# Joining four oriented forests

The two slots on each axis are indexed by the current piece's walls.
Across a cut, the child beyond the old records swaps its two parallel
slots. The new records in both children now refer to the same color.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace ForestProof
variable {k : ℕ} {d : Bool} {U V S T A B C D : Family} {a b q : Rect}
variable {w v z : Wall} {p t : ℝ}
abbrev Records := Wall → Family
variable {M N : Records}

def put (M : Records) (w : Wall) (A : Family) : Records :=
  fun z => if z = w then A else M z

@[simp] theorem put_same (M : Records) (w : Wall) (A : Family) :
    put M w A w = A := ite_eq_left rfl

@[simp] theorem put_other (h : z ≠ w) (M : Records) (A : Family) :
    put M w A z = M z := ite_eq_right h

def switch (w z : Wall) : Wall :=
  if z = w then opp w else if z = opp w then w else z

@[simp] theorem switch_self (w : Wall) : switch w w = opp w := ite_eq_left rfl

@[simp] theorem switch_opp (w : Wall) : switch w (opp w) = w := by simp [switch]

theorem switch_other (e : z ≠ w) (f : z ≠ opp w) : switch w z = z := by simp [switch,e,f]

@[simp] theorem switch_switch (w z : Wall) : switch w (switch w z) = z := by
  by_cases e : z = w
  · subst z
    simp
  by_cases f : z = opp w
  · subst z
    simp
  rw [switch_other e f,switch_other e f]

@[simp] theorem switch_axis (w z : Wall) : (switch w z).1 = z.1 := by
  by_cases e : z = w
  · subst z
    simp
  by_cases f : z = opp w
  · subst z
    simp
  rw [switch_other e f]

/-- A covering forest for each of the four current slots, constrained by
the older records assigned to this slot. -/
def Bundle (k : ℕ) (U : Family) (M : Records) : Prop :=
  ∃ P : Wall → Family,
    (∀ z, P z ⊆ U ∧ Grove k z.1 U (M z) (P z)) ∧
    ∀ a ∈ U, ∃ z, a ∈ P z

theorem Bundle.empty (k : ℕ) (M : Records) : Bundle k ∅ M :=
  ⟨fun _ => ∅,fun z => ⟨Subset.rfl,Grove.empty _ _ _ _⟩,by simp⟩

theorem Bundle.restore (h : Bundle k U N)
    (f : ∀ z q, Tight U q → (∀ a ∈ N z, a.Apart q) → ∀ a ∈ M z, a.Apart q) :
    Bundle k U M := by
  obtain ⟨P,g,c⟩ := h
  exact ⟨P,fun z => ⟨(g z).1,(g z).2.relax Subset.rfl (f z)⟩,c⟩

theorem Bundle.join (cut : SplitAt (edge w) p U V) (l : Bundle k U M) (r : Bundle k V M) :
    Bundle k (U ∪ V) M := by
  obtain ⟨P,f,c⟩ := l
  obtain ⟨Q,g,d⟩ := r
  refine ⟨fun z => P z ∪ Q z,
    fun z => ⟨union_subset_union (f z).1 (g z).1,
      Grove.join cut (f z).2 (g z).2⟩,?_⟩
  intro a ha
  rcases mem_union.mp ha with e|e
  · obtain ⟨z,h⟩ := c a e
    exact ⟨z,mem_union_left _ h⟩
  · obtain ⟨z,h⟩ := d a e
    exact ⟨z,mem_union_right _ h⟩

/-- All records previously at w end at or before the cut, so the slot
opposite the cut can safely take the color previously used at w. -/
theorem Bundle.far (h : Bundle k U (put M w A))
    (old : ∀ a ∈ M w, (edge w a).r ≤ p) (right : ∀ b ∈ U, p ≤ (edge w b).l) :
    Bundle k U (put M (opp w) A) := by
  obtain ⟨P,g,c⟩ := h
  refine ⟨fun z => P (switch w z),?_,?_⟩
  · intro z
    obtain ⟨s,f⟩ := g (switch w z)
    rw [switch_axis] at f
    refine ⟨s,f.relax Subset.rfl ?_⟩
    intro q tq avoid a ha
    by_cases e : z = w
    · subst z
      rw [put_other (ne_opp w)] at ha
      exact apart_of_edge w (Or.inl ((old a ha).trans (tq.low right)))
    by_cases j : z = opp w
    · subst z
      rw [put_same] at ha
      rw [switch_opp,put_same] at avoid
      exact avoid _ ha
    rw [put_other j] at ha
    rw [switch_other e j,put_other e] at avoid
    exact avoid _ ha
  · intro a ha
    obtain ⟨z,e⟩ := c _ ha
    exact ⟨switch w z,by simpa⟩

/-- Install the newly assigned row in the vacant slot. -/
theorem Bundle.wrap (h : Bundle k U (put M w A)) (empty : M w = ∅)
    (hp : Packing A) (sm : A.card ≤ k) (line : ∃ t, ∀ a ∈ A, (view w.1 a).y.Hit t) :
    Bundle k (A ∪ U) M := by
  obtain ⟨P,g,c⟩ := h
  refine ⟨put P w (A ∪ P w),?_,?_⟩
  · intro z
    by_cases e : z = w
    · subst z
      obtain ⟨s,f⟩ := g w
      rw [put_same] at f
      rw [put_same,empty]
      have hs := union_subset_union (Subset.refl A) s
      exact ⟨hs,Grove.tree hs (f.adjoin Subset.rfl hp sm line)⟩
    obtain ⟨s,f⟩ := g z
    rw [put_other e] at f
    rw [put_other e]
    exact ⟨s.trans subset_union_right,f.relax subset_union_right (fun _ _ k => k)⟩
  · intro a ha
    rcases mem_union.mp ha with e|e
    · exact ⟨w,by rw [put_same]; exact mem_union_left _ e⟩
    obtain ⟨z,m⟩ := c _ e
    refine ⟨z,?_⟩
    by_cases d : z = w
    · subst z
      rw [put_same]
      exact mem_union_right _ m
    rw [put_other d]
    exact m

theorem Bundle.finish (h : Bundle k U M) :
    ∃ f : Fin 4 → Family,
      (∀ i, f i ⊆ U ∧ (Rows k (f i) ∨ Rows k ((f i).image Rect.turn))) ∧
      ∀ a ∈ U, ∃ i, a ∈ f i := by
  obtain ⟨P,g,c⟩ := h
  let e := Fintype.equivFinOfCardEq (α := Wall) (n := 4) (by
    simp [Wall,Fintype.card_prod,Fintype.card_bool])
  refine ⟨fun i => P (e.symm i),?_,?_⟩
  · intro i
    let z := e.symm i
    refine ⟨(g z).1,?_⟩
    have f := (g z).2.finish
    cases hz : z.1 <;> rw [hz] at f
    · change Rows k ((P z).image id) at f
      rw [image_id] at f
      exact Or.inl f
    · exact Or.inr f
  · intro a ha
    obtain ⟨z,hz⟩ := c a ha
    exact ⟨e z,by simpa⟩

end ForestProof
end Guillotine
