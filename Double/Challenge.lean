module

public import Support

@[expose] public section

/-! Two independent partitions of a packing. Any witness in the member
list may extend beyond the walls of its support box. -/
open Classical Finset
noncomputable section
namespace CutCount

def HSupport.load (p : HSupport) (rect : ℕ → Box) (w : ℕ → ℝ) (z : ℝ) :=
  ∑ i ∈ p.members with (rect i).X.hit z, w i

structure Profile (L : ℝ) (F : Finset ℕ) (rect : ℕ → Box) (w : ℕ → ℝ) (p : HSupport) : Prop where
  nonneg : 0 ≤ p.cap
  size : (p.lines.card : ℝ) ≤ L
  list_sub : p.members ⊆ F
  overlap : ∀ i ∈ p.members, ∃ y, (rect i).Y.hit y ∧ p.box.Y.hit y
  anchor_load : ∀ z ∈ p.anchor, (∑ i ∈ p.members, w i) < L * p.load rect w z
  gap_cap : ∀ g : Span, g.within p.box.X → (∀ z ∈ p.anchor, ¬g.hit z) →
    (∑ i ∈ F with (rect i).within p.box ∧ (rect i).X.within g, w i) ≤ p.cap

structure Scheme (L : ℝ) (F : Finset ℕ) (rect : ℕ → Box) (w : ℕ → ℝ)
    (H : Finset HSupport) : Prop where
  tested : ∀ p ∈ H, Profile L F rect w p
  depth : ∀ x y, ((H.filter fun p => p.box.hit x y).card : ℝ) ≤ L

def Mark (H : Finset HSupport) (R : Box) (u : ℝ) :=
  ∃ p ∈ H, p.marks R ∧ u ≤ p.cap

def DoubleCutBound : Prop :=
  ∀ (L : ℝ) (F E : Finset ℕ) (rect : ℕ → Box) (w : ℕ → ℝ)
    (H V : Finset HSupport), 2 ≤ L →
    (∀ i ∈ F, 0 ≤ w i) →
    (∀ i ∈ F, ∀ j ∈ F, (rect i).meets (rect j) → i = j) →
    E ⊆ F → Scheme L F rect w H → Scheme L F (fun i => (rect i).turn) w V →
    (∀ i ∈ E, Mark H (rect i) (w i) ∧ Mark V (rect i).turn (w i)) →
    (∑ i ∈ E, w i) ≤ 8 * L^4 * ((∑ p ∈ H, p.cap) + ∑ q ∈ V, q.cap)

end CutCount
