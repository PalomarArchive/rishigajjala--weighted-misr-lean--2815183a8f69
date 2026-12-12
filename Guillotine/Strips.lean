module

public import Guillotine.Marks

@[expose] public section

/-! The median split in the strip immediately before the first inherited black
mark. The argument on the right is the same proof on the reverse order. -/
namespace Guillotine
open Finset
variable {α : Type*} [LinearOrder α]

def inside (S : Finset α) (l r : α) : Finset α :=
  S.filter fun z => l < z ∧ z < r

/-- The red marks in the strip directly left of black mark p. -/
def gap (B R : Finset α) (p : α) : Finset α :=
  R.filter fun z => z < p ∧ ∀ q ∈ B, q < p → q < z

def Median (z : α) (G : Finset α) : Prop :=
  z ∈ G ∧ 2 * (G.filter (· < z)).card ≤ G.card ∧
    2 * (G.filter (z < ·)).card ≤ G.card

/-- The last field records removal of a full-width fragment. If a child reaches
from the chosen median z to the old wall p, then a new mark in that strip
cannot be strictly between z and p. -/
structure StripEnd (b : ℕ) (B R N : Finset α) (l r : α) : Prop where
  outside : Before N (inside B l r)
  ordinary : ∀ x ∈ N, ∀ p ∈ inside B l r, (R.filter (· < p)).card = 0 →
    b ≤ (B.filter (· < p)).card
  split : ∀ p ∈ inside B l r, (∀ q ∈ inside B l r, p ≤ q) →
    (gap B R p).Nonempty → ∃ z, Median z (gap B R p) ∧
      (l < z → ∀ x ∈ N, x ≤ z)

lemma left_eq {V S : Finset α} {p : α} (hp : p ∈ V)
    (least : ∀ q ∈ V, p ≤ q) : leftOf S V = S.filter (· < p) := by
  ext x
  simp only [leftOf, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2 p hp⟩, fun h => ⟨h.1, fun y hy =>
    lt_of_lt_of_le h.2 (least y hy)⟩⟩

lemma StripEnd.rule {b : ℕ} {B R N T : Finset α} {l r : α}
    (hr : StripEnd b B R N l r) (ht : T ⊆ inside R l r) :
    EndRule b B R (inside B l r) N T where
  outside := hr.outside
  replace := by
    intro hv hn hzero
    obtain ⟨x,hx⟩ := hn
    have hp := min'_mem _ hv
    have least := fun q hq => min'_le _ q (show q ∈ inside B l r from hq)
    rw [left_eq hp least] at hzero ⊢
    exact hr.ordinary x hx _ hp hzero
  halve := by
    intro hv x hx
    let p := (inside B l r).min' hv
    have hp : p ∈ inside B l r := min'_mem _ hv
    have least : ∀ q ∈ inside B l r, p ≤ q := fun q hq => min'_le _ q hq
    rw [left_eq hp least]
    let G := gap B R p
    let W := T.filter (· < x)
    have wg : W ⊆ G := by
      intro z hz
      obtain ⟨zt,zx⟩ := mem_filter.mp hz
      obtain ⟨zr,lz,zr'⟩ := mem_filter.mp (ht zt)
      refine mem_filter.mpr ⟨zr, zx.trans (hr.outside x hx p hp), ?_⟩
      intro q hq qp
      by_contra! notBefore
      have hh : q ∈ inside B l r := mem_filter.mpr
        ⟨hq, lz.trans_le notBefore, qp.trans (mem_filter.mp hp).2.2⟩
      exact (not_lt_of_ge (least q hh)) qp
    have gg : G ⊆ R.filter (· < p) := by
      intro z hz
      obtain ⟨h,h',_⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,h'⟩
    apply le_trans _ (card_le_card gg)
    rcases G.eq_empty_or_nonempty with he | hn
    · have c := card_le_card wg
      have hzero : G.card = 0 := by rw [he]; rfl
      change 2 * W.card ≤ G.card
      omega
    obtain ⟨z,⟨_,lhalf,rhalf⟩,block⟩ := hr.split p hp least hn
    rcases lt_or_ge l z with lz | zl
    · have wl : W ⊆ G.filter (· < z) := by
        intro a ha
        exact mem_filter.mpr ⟨wg ha, ((mem_filter.mp ha).2).trans_le (block lz x hx)⟩
      exact (Nat.mul_le_mul_left _ (card_le_card wl)).trans lhalf
    · have wr : W ⊆ G.filter (z < ·) := by
        intro a ha
        have la := (mem_filter.mp (ht (mem_filter.mp ha).1)).2.1
        exact mem_filter.mpr ⟨wg ha, lt_of_le_of_lt zl la⟩
      exact (Nat.mul_le_mul_left _ (card_le_card wr)).trans rhalf

lemma inside_dual (B : Finset α) (l r : α) :
    inside (α := αᵒᵈ) B r l = inside B l r := by
  apply Finset.ext (α := α)
  intro x
  change x ∈ B.filter (fun z : α => z < r ∧ l < z) ↔ x ∈ B.filter (fun z : α => l < z ∧ z < r)
  simp only [mem_filter]
  exact and_congr_right fun _ => and_comm

/-- The black mark invariant after the balanced searches in all ordinary strips. -/
theorem balanced {b h : ℕ} {B R N M T : Finset α} {l r : α}
    (ok : Safe b h B R) (rc : R.card.size ≤ h)
    (tn : T ⊆ inside R l r) (cn : N.card ≤ b) (cm : M.card ≤ b)
    (left : StripEnd b B R N l r) (right : StripEnd (α := αᵒᵈ) b B R M r l) :
    Safe b h (inside B l r ∪ N ∪ M) T := by
  have tr : T ⊆ R := Subset.trans tn (filter_subset _ _)
  have inv : T ⊆ inside (α := αᵒᵈ) R r l := by rw [inside_dual]; exact tn
  have hr := right.rule inv
  rw [inside_dual] at hr
  exact ok.step rc (filter_subset _ _) tr cn cm (left.rule tn) hr
end Guillotine
