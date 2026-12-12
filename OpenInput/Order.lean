module

public import OpenInput.Solution

@[expose] public section

/-!
# Dependence only on endpoint comparisons

Holding the labels and weights fixed, any two real-coordinate inputs
having the same strict comparisons, including all ties, produce identical
integer instances and identical solver outputs. No comparisons between
the two different coordinate axes are necessary.
-/
open Classical Finset
noncomputable section
namespace MWISR.OpenInput
set_option autoImplicit false

variable {s : Family} {R : Rectangles} {f : ℕ → Seg} {i j : ℕ}
variable {X : Finset ℝ} {x y : ℝ} {I J : Seg}

open GridMW (endpoints Xends Yends marker)

abbrev Tag := ℕ × Bool

def tags (s : Family) : Finset Tag := s ×ˢ (univ : Finset Bool)

def endpoint (f : ℕ → Seg) (k : Tag) : ℝ :=
  if k.2 then (f k.1).hi else (f k.1).lo

def AxisOrder (s : Family) (f g : ℕ → Seg) : Prop :=
  ∀ a ∈ tags s, ∀ b ∈ tags s,
    endpoint f a < endpoint f b ↔ endpoint g a < endpoint g b

def SameOrder (s : Family) (R S : Rectangles) : Prop :=
  AxisOrder s (fun i => (R i).X) (fun i => (S i).X) ∧
    AxisOrder s (fun i => (R i).Y) (fun i => (S i).Y)

variable {g : ℕ → Seg} {a b : Tag} {S : Rectangles}

theorem tag_mem (hi : i ∈ s) (d : Bool) : (i,d) ∈ tags s :=
  mem_product.mpr ⟨hi,mem_univ _⟩

theorem endpoints_image (s : Family) (f : ℕ → Seg) :
    (tags s).image (endpoint f) = endpoints s f := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i,d⟩,m,rfl⟩ := mem_image.mp hx
    have hi : i ∈ s := (mem_product.mp m).1
    cases d
    · exact start_mem f hi
    · exact end_mem f hi
  · intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(i,false),tag_mem m _,rfl⟩
    · obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(i,true),tag_mem m _,rfl⟩

private theorem count_distinct (u : Finset Tag) (p q : Tag → ℝ)
    (h : ∀ i ∈ u, ∀ j ∈ u, p i = p j ↔ q i = q j) :
    (u.image p).card = (u.image q).card := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert k u hk ih =>
    have he := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have e : p k ∈ u.image p ↔ q k ∈ u.image q := by
      rw [mem_image,mem_image]
      exact exists_congr fun i => and_congr_right fun hi =>
        h i (mem_insert_of_mem hi) k (mem_insert_self _ _)
    rw [image_insert,image_insert]
    by_cases hp : p k ∈ u.image p
    · rw [insert_eq_of_mem hp,insert_eq_of_mem (e.mp hp),he]
    · rw [card_insert_of_notMem hp,card_insert_of_notMem (mt e.mpr hp),he]

theorem AxisOrder.ties (h : AxisOrder s f g) (ha : a ∈ tags s) (hb : b ∈ tags s) :
    endpoint f a = endpoint f b ↔ endpoint g a = endpoint g b := by
  have ab := h a ha b hb
  have ba := h b hb a ha
  constructor
  · intro k
    exact le_antisymm (le_of_not_gt (mt ba.mpr (not_lt_of_ge k.le)))
      (le_of_not_gt (mt ab.mpr (not_lt_of_ge k.ge)))
  · intro k
    exact le_antisymm (le_of_not_gt (mt ba.mp (not_lt_of_ge k.le)))
      (le_of_not_gt (mt ab.mp (not_lt_of_ge k.ge)))

theorem AxisOrder.ranks (h : AxisOrder s f g) (ha : a ∈ tags s) :
    marker (endpoints s f) (endpoint f a) = marker (endpoints s g) (endpoint g a) := by
  have hf : ((tags s).filter (fun i => endpoint f i < endpoint f a)) =
      ((tags s).filter (fun i => endpoint g i < endpoint g a)) := by
    exact filter_congr (fun i hi => h _ hi _ ha)
  unfold marker
  rw [← endpoints_image,← endpoints_image,filter_image,filter_image,hf]
  have e := count_distinct ((tags s).filter (fun i => endpoint g i < endpoint g a))
    (endpoint f) (endpoint g)
    (fun _ hi _ hj => h.ties (mem_filter.mp hi).1 (mem_filter.mp hj).1)
  rw [e]

private theorem seg_eq (p : I.lo = J.lo) (q : I.hi = J.hi) : I = J := by
  cases I
  cases J
  congr

theorem AxisOrder.shrink_eq (h : AxisOrder s f g) (hi : i ∈ s) :
    shrink (endpoints s f) (f i) = shrink (endpoints s g) (g i) := by
  have e : (f i).lo < (f i).hi ↔ (g i).lo < (g i).hi :=
    h _ (tag_mem hi false) _ (tag_mem hi true)
  have hlo := h.ranks (tag_mem hi false)
  have hhi := h.ranks (tag_mem hi true)
  simp [endpoint] at hlo hhi
  unfold shrink
  by_cases p : (f i).lo < (f i).hi
  · rw [dite_eq_left ⟨start_mem f hi,p⟩,dite_eq_left ⟨start_mem g hi,e.mp p⟩]
    apply seg_eq <;> simp only [hlo,hhi]
  · rw [dite_eq_right (fun x => p x.2),dite_eq_right (fun x => p (e.mpr x.2))]

theorem AxisOrder.widen_eq (h : AxisOrder s f g) (hi : i ∈ s) :
    widen (endpoints s f) (f i) = widen (endpoints s g) (g i) := by
  have hlo := h.ranks (tag_mem hi false)
  have hhi := h.ranks (tag_mem hi true)
  simp [endpoint] at hlo hhi
  apply seg_eq <;> simp only [widen,hlo,hhi]

theorem SameOrder.shrunk_eq (h : SameOrder s R S) : shrunk s R = shrunk s S := by
  funext i
  by_cases hi : i ∈ s
  · rw [shrunk,shrunk,ite_eq_left hi,ite_eq_left hi]
    exact congrArg₂ Box.mk (h.1.shrink_eq hi) (h.2.shrink_eq hi)
  · simp [shrunk,hi]

theorem SameOrder.widened_eq (h : SameOrder s R S) : widened s R = widened s S := by
  funext i
  by_cases hi : i ∈ s
  · rw [widened,widened,ite_eq_left hi,ite_eq_left hi]
    exact congrArg₂ Box.mk (h.1.widen_eq hi) (h.2.widen_eq hi)
  · simp [widened,hi]

theorem SameOrder.outputs (h : SameOrder s R S) (ε : ℝ) (w : Values) :
    interiorAlgorithm ε s R w = interiorAlgorithm ε s S w ∧
    interiorLPAlgorithm s R w = interiorLPAlgorithm s S w ∧
    rankedAlgorithm ε s R w = rankedAlgorithm ε s S w ∧
    rankedLPAlgorithm s R w = rankedLPAlgorithm s S w := by
  simp [interiorAlgorithm,interiorLPAlgorithm,rankedAlgorithm,rankedLPAlgorithm,
    h.shrunk_eq,h.widened_eq]

end MWISR.OpenInput
