module

public import OpenInput.Rank

@[expose] public section

/-!
# Witnesses for point constraints

For the forward direction, an arbitrary real point may be strictly inside
an endpoint gap. Subtracting two from its marker keeps it inside every
shrunk interval whose open original contained it. For the converse, a
finite family containing a transformed point has a common original point
obtained from the extreme endpoints. The witness is used in the proof only.
-/
open Classical Finset
noncomputable section
namespace MWISR.OpenInput
set_option autoImplicit false

variable {s : Family} {R : Rectangles} {f : ℕ → Seg} {i j : ℕ}
variable {X : Finset ℝ} {x y : ℝ} {I J : Seg}

open GridMW (endpoints Xends Yends marker mark_sep mark_mono)

theorem shrink_hit (a : I.lo ∈ X) (h : I.lo < I.hi) :
    (shrink X I).Hit x ↔ marker X I.lo + 1 ≤ x ∧ x ≤ marker X I.hi - 1 := by
  rw [shrink,dite_eq_left ⟨a,h⟩]
  rfl

theorem shrink_forward (a : I.lo ∈ X) (h : I.InteriorHit x) :
    (shrink X I).Hit (marker X x - 2) := by
  rw [shrink_hit a (h.1.trans h.2)]
  constructor
  · linarith [mark_sep a h.1]
  · linarith [mark_mono X h.2.le]

theorem widen_forward (X : Finset ℝ) (h : I.Hit x) :
    (widen X I).Hit (marker X x) := by
  change marker X I.lo - 1 ≤ _ ∧ _ ≤ marker X I.hi + 1
  constructor <;> linarith [mark_mono X h.1,mark_mono X h.2]

theorem shrink_recover (s : Family) (f : ℕ → Seg) (x : ℝ)
    (h : ∀ i ∈ s, (f i).lo ∈ X ∧ (f i).lo < (f i).hi ∧ (shrink X (f i)).Hit x) :
    ∃ p : ℝ, ∀ i ∈ s, (f i).InteriorHit p := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,hl⟩ := exists_max_image s (fun i => (f i).lo) hs
    obtain ⟨j,hj,hr⟩ := exists_min_image s (fun i => (f i).hi) hs
    obtain ⟨a,p,e⟩ := h i hi
    obtain ⟨b,q,g⟩ := h j hj
    have lo := ((shrink_hit a p).mp e).1
    have up := ((shrink_hit b q).mp g).2
    have lt : (f i).lo < (f j).hi := by
      by_contra! k
      linarith [mark_mono X k]
    refine ⟨((f i).lo + (f j).hi)/2,?_⟩
    intro k hk
    exact ⟨(hl k hk).trans_lt (by linarith),(lt_of_lt_of_le (by linarith) (hr k hk))⟩
  · exact ⟨0,fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem widen_recover (s : Family) (f : ℕ → Seg) (x : ℝ)
    (h : ∀ i ∈ s, (f i).hi ∈ X ∧ (widen X (f i)).Hit x) :
    ∃ p : ℝ, ∀ i ∈ s, (f i).Hit p := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,hl⟩ := exists_max_image s (fun i => (f i).lo) hs
    refine ⟨(f i).lo,?_⟩
    intro j hj
    refine ⟨hl j hj,?_⟩
    have lo : marker X (f i).lo - 1 ≤ x := (h i hi).2.1
    have up : x ≤ marker X (f j).hi + 1 := (h j hj).2.2
    by_contra! k
    linarith [mark_sep (h j hj).1 k]
  · exact ⟨0,fun i hi => (hs ⟨i,hi⟩).elim⟩

/-- Every label covering a point in A covers one common point in B.
The image is allowed to acquire more labels. -/
def Carries (s : Family) (A B : ℕ → Point → Prop) : Prop :=
  ∀ p : Point, ∃ q : Point, ∀ i ∈ s, A i p → B i q

theorem shrunk_forward (s : Family) (R : Rectangles) :
    Carries s (fun i => (R i).InteriorHit) (fun i => (shrunk s R i).Hit) := by
  intro p
  refine ⟨(marker (Xends s R) p.1 - 2,marker (Yends s R) p.2 - 2),?_⟩
  intro i hi h
  rw [shrunk,ite_eq_left hi]
  exact ⟨shrink_forward (start_mem _ hi) h.1,shrink_forward (start_mem _ hi) h.2⟩

theorem widened_forward (s : Family) (R : Rectangles) :
    Carries s (fun i => (R i).Hit) (fun i => (widened s R i).Hit) := by
  intro p
  refine ⟨(marker (Xends s R) p.1,marker (Yends s R) p.2),?_⟩
  intro i hi h
  rw [widened,ite_eq_left hi]
  exact ⟨widen_forward _ h.1,widen_forward _ h.2⟩

theorem shrunk_back (hR : ∀ i ∈ s, (R i).PositiveArea) :
    Carries s (fun i => (shrunk s R i).Hit) (fun i => (R i).InteriorHit) := by
  intro p
  let T := s.filter fun i => (shrunk s R i).Hit p
  have h : ∀ i ∈ T, i ∈ s ∧ (shrink (Xends s R) (R i).X).Hit p.1 ∧
      (shrink (Yends s R) (R i).Y).Hit p.2 := by
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    rw [shrunk,ite_eq_left m] at e
    exact ⟨m,e⟩
  obtain ⟨x,hx⟩ := shrink_recover (X := Xends s R) T (fun i => (R i).X) p.1
    (fun i hi => ⟨start_mem _ (h i hi).1,(hR _ (h i hi).1).1,(h i hi).2.1⟩)
  obtain ⟨y,hy⟩ := shrink_recover (X := Yends s R) T (fun i => (R i).Y) p.2
    (fun i hi => ⟨start_mem _ (h i hi).1,(hR _ (h i hi).1).2,(h i hi).2.2⟩)
  refine ⟨(x,y),?_⟩
  intro i hi hit
  have ht : i ∈ T := mem_filter.mpr ⟨hi,hit⟩
  exact ⟨hx i ht,hy i ht⟩

theorem widened_back (s : Family) (R : Rectangles) :
    Carries s (fun i => (widened s R i).Hit) (fun i => (R i).Hit) := by
  intro p
  let T := s.filter fun i => (widened s R i).Hit p
  have h : ∀ i ∈ T, i ∈ s ∧ (widen (Xends s R) (R i).X).Hit p.1 ∧
      (widen (Yends s R) (R i).Y).Hit p.2 := by
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    rw [widened,ite_eq_left m] at e
    exact ⟨m,e⟩
  obtain ⟨x,hx⟩ := widen_recover (X := Xends s R) T (fun i => (R i).X) p.1
    (fun i hi => ⟨end_mem _ (h i hi).1,(h i hi).2.1⟩)
  obtain ⟨y,hy⟩ := widen_recover (X := Yends s R) T (fun i => (R i).Y) p.2
    (fun i hi => ⟨end_mem _ (h i hi).1,(h i hi).2.2⟩)
  refine ⟨(x,y),?_⟩
  intro i hi hit
  have ht : i ∈ T := mem_filter.mpr ⟨hi,hit⟩
  exact ⟨hx i ht,hy i ht⟩

end MWISR.OpenInput
