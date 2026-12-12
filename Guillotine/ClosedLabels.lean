module

public import Guillotine.ClosedTransfer

@[expose] public section

/-!
# Repeated rectangles and real weights

The geometric DP has one entry per distinct rectangle. Use the heaviest
label in each nonempty fiber of the encoding. No closed packing can
contain two labels from one fiber. After a geometric answer is selected,
the owner map is one-to-one on it and preserves its total weight.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
open MWISR

variable {s U V T : Family} {R : Rectangles} {w : Values} {i j : ℕ} {d : Bool} {p : ℝ}
variable {A B : Finset Rect} {a b : Rect}
namespace ClosedGrid
open GridMW (endpoints Xends Yends marker mark_sep mark_mono)
open OpenInput (widen widened end_mem)
open GridDP (proj)

def input (s : Family) (R : Rectangles) : Finset Rect := s.image (embed s R)

def fiber (s : Family) (R : Rectangles) (a : Rect) : Family :=
  s.filter fun i => embed s R i = a

def owner (s : Family) (R : Rectangles) (w : Values) (a : Rect) : ℕ :=
  if h : (fiber s R a).Nonempty then (exists_max_image _ w h).choose else 0

def price (s : Family) (R : Rectangles) (w : Values) (a : Rect) : ℝ :=
  w (owner s R w a)

def decode (s : Family) (R : Rectangles) (w : Values) (A : Finset Rect) : Family :=
  A.image (owner s R w)

theorem input_card (s : Family) (R : Rectangles) : (input s R).card ≤ s.card :=
  card_image_le

theorem owner_ok (w : Values) (ha : a ∈ input s R) :
    owner s R w a ∈ s ∧ embed s R (owner s R w a) = a ∧
      ∀ i ∈ s, embed s R i = a → w i ≤ price s R w a := by
  obtain ⟨j,hj,e⟩ := mem_image.mp ha
  have h : (fiber s R a).Nonempty := ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
  obtain ⟨m,mx⟩ := (exists_max_image _ w h).choose_spec
  obtain ⟨u,v⟩ := mem_filter.mp m
  simp only [price,owner,dite_eq_left h]
  exact ⟨u,v,fun i hi f => mx i (mem_filter.mpr ⟨hi,f⟩)⟩

theorem price_nonneg (R : Rectangles) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∀ a ∈ input s R, 0 ≤ price s R w a :=
  fun _ ha => hw _ (owner_ok w ha).1

theorem image_sub (R : Rectangles) (h : T ⊆ s) :
    T.image (embed s R) ⊆ input s R := image_mono (embed s R) h

theorem image_weight (w : Values) (h : T ∈ packings s R) :
    (∑ i ∈ T, w i) ≤ ∑ a ∈ T.image (embed s R), price s R w a := by
  have t := mem_powerset.mp (mem_filter.mp h).1
  rw [sum_image (injective h)]
  apply sum_le_sum
  intro i hi
  have m : embed s R i ∈ input s R := mem_image_of_mem _ (t hi)
  exact (owner_ok w m).2.2 _ (t hi) rfl

theorem decode_sub (w : Values) (h : A ⊆ input s R) : decode s R w A ⊆ s := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact (owner_ok w (h ha)).1

theorem reencode (w : Values) (h : A ⊆ input s R) :
    (decode s R w A).image (embed s R) = A := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    rw [(owner_ok w (h hb)).2.1]
    exact hb
  · intro ha
    exact mem_image.mpr ⟨_,mem_image_of_mem _ ha,(owner_ok w (h ha)).2.1⟩

theorem owner_inj (w : Values) (h : A ⊆ input s R) : Set.InjOn (owner s R w) ↑A := by
  intro a ha b hb e
  rw [← (owner_ok w (h ha)).2.1,e,(owner_ok w (h hb)).2.1]

theorem decode_inj (w : Values) (h : A ⊆ input s R) :
    Set.InjOn (embed s R) ↑(decode s R w A) := by
  intro i hi j hj e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [(owner_ok w (h ha)).2.1,(owner_ok w (h hb)).2.1] at e
  rw [e]

theorem decode_sep (w : Values) (h : A ⊆ input s R) (sep : Sep A) :
    ClosedSep R (decode s R w A) := by
  apply pull_sep (decode_sub w h) (decode_inj w h)
  rw [reencode w h]
  exact sep

theorem decode_weight (w : Values) (h : A ⊆ input s R) :
    (∑ i ∈ decode s R w A, w i) = ∑ a ∈ A, price s R w a := by
  rw [decode,sum_image (owner_inj w h)]
  rfl

end ClosedGrid
end Guillotine
