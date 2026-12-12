module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The vertical record of a node consists of black coordinates B and red coordinates R.
Black coordinates are mandatory cuts. A row member hit by one is deferred.
The invariant bounds the number of black coordinates, without a depth parameter.
-/
namespace Guillotine
open Finset
variable {α : Type*} [LinearOrder α]

def Before (U V : Finset α) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, u < v

lemma Before.swap {U V : Finset α} (h : Before U V) : Before (α := αᵒᵈ) V U :=
  fun v hv u hu => h u hu v hv

lemma Before.disj {U V : Finset α} (h : Before U V) : Disjoint U V :=
  Finset.disjoint_left.mpr fun x u v => (lt_irrefl x) (h x u x v)

lemma Before.pair {U V W : Finset α} (h : Before U V) (g : Before U W) :
    Before U (V ∪ W) := by
  intro u hu v hv
  rcases mem_union.mp hv with h' | h'
  · exact h u hu v h'
  · exact g u hu v h'

/-- All coordinates of the first set strictly to the left of the second. -/
def leftOf (S V : Finset α) := S.filter fun r => ∀ p ∈ V, r < p

lemma leftOf_sub (S V : Finset α) : leftOf S V ⊆ S := filter_subset _ _

lemma leftOf_before (S V : Finset α) : Before (leftOf S V) V :=
  fun _ h => (mem_filter.mp h).2

/-- A block of black coordinates, plus the binary sizes of the red sets outside. -/
def Safe (b h : ℕ) (B R : Finset α) : Prop :=
  ∀ X ⊆ B, X.Nonempty → ∀ L ⊆ R, ∀ U ⊆ R, Before L X → Before X U →
    X.card + b * L.card.size + b * U.card.size ≤ 2 * b * (h+1)

lemma Safe.bound {b h : ℕ} {B R : Finset α} (ok : Safe b h B R) :
    B.card ≤ 2*b*(h+1) := by
  rcases B.eq_empty_or_nonempty with hh | hh
  · simp [hh]
  have := ok B (by exact fun _ e => e) hh ∅ (empty_subset R) ∅ (empty_subset R)
    (by simp [Before]) (by simp [Before])
  simpa using this

lemma Safe.thin {b h : ℕ} {B R : Finset α} (r : R.card.size ≤ h)
    (t : B.card ≤ 2*b) : Safe b h B R := by
  intro X hX _ L hL U hU _ _
  have h₁ := (card_le_card hX).trans t
  have h₂ := Nat.mul_le_mul_left b ((Nat.size_le_size (card_le_card hL)).trans r)
  have h₃ := Nat.mul_le_mul_left b ((Nat.size_le_size (card_le_card hU)).trans r)
  linarith

lemma Safe.restrict {b h : ℕ} {B R B' R' : Finset α}
    (ok : Safe b h B R) (a : B' ⊆ B) (d : R' ⊆ R) : Safe b h B' R' :=
  fun X hX hx L hL U hU => ok X (Subset.trans hX a) hx L
    (Subset.trans hL d) U (Subset.trans hU d)

lemma digit_drop {n m : ℕ} (h : 2*n ≤ m) (hm : 0 < m) :
    n.size + 1 ≤ m.size := by
  by_cases h0 : n = 0
  · subst n
    rw [Nat.size_zero]
    exact Nat.size_pos.mpr hm
  have hh : Nat.bit false n ≠ 0 := by simpa [Nat.bit_false] using h0
  have hx := Nat.size_bit hh
  rw [Nat.bit_false] at hx
  change n.size.succ ≤ _
  rw [← hx]
  exact Nat.size_le_size h

/-- V consists of surviving old black coordinates. N is the new group on this end.
For nonempty V and N, either enough old black coordinates were dropped, or the
first median has halved the number of red coordinates beyond each new mark. -/
structure EndRule (b : ℕ) (B R V N T : Finset α) : Prop where
  outside : Before N V
  replace : V.Nonempty → N.Nonempty → (leftOf R V).card = 0 →
    b ≤ (leftOf B V).card
  halve : V.Nonempty → ∀ x ∈ N, 2 * (T.filter (· < x)).card ≤ (leftOf R V).card

/-- Pay for one end of a child block X. It contains Y from V. Z ⊆ N is the
part on this end, with red witnesses L beyond it. D is a set of available
parent black coordinates, A the new red witnesses at this end. -/
lemma payment {b : ℕ} {B R V N T X Y Z L : Finset α}
    (rule : EndRule b B R V N T) (rsub : T ⊆ R) (y : Y.Nonempty)
    (yv : Y ⊆ V) (yx : Y ⊆ X) (zn : Z ⊆ N) (zx : Z ⊆ X) (zc : Z.card ≤ b)
    (lt : L ⊆ T) (lx : Before L X) :
    ∃ D ⊆ B, Before D V ∧ ∃ A ⊆ R, Before A (D ∪ Y) ∧
      Z.card + b * L.card.size ≤ D.card + b * A.card.size := by
  have vv : V.Nonempty := y.mono yv
  rcases Z.eq_empty_or_nonempty with hz | hz
  · refine ⟨∅, empty_subset B, by simp [Before], L, Subset.trans lt rsub, ?_, ?_⟩
    · simpa using (show Before L Y from fun a ha e he => lx a ha e (yx he))
    · simp [hz]
  obtain ⟨x,hx⟩ := hz
  have hhalf := rule.halve vv x (zn hx)
  have sub : L ⊆ T.filter (· < x) := fun a ha => mem_filter.mpr ⟨lt ha,lx a ha x (zx hx)⟩
  have hl : 2*L.card ≤ (leftOf R V).card :=
    (Nat.mul_le_mul_left 2 (card_le_card sub)).trans hhalf
  by_cases he : (leftOf R V).card = 0
  · have replace := rule.replace vv ⟨x, zn hx⟩ he
    have le : L.card = 0 := by omega
    refine ⟨leftOf B V, leftOf_sub _ _, leftOf_before _ _, ∅,
      empty_subset R, by simp [Before], ?_⟩
    simpa [le] using zc.trans replace
  · have dig := Nat.mul_le_mul_left b (digit_drop hl (Nat.pos_of_ne_zero he))
    refine ⟨∅, empty_subset B, by simp [Before], leftOf R V, leftOf_sub _ _, ?_, ?_⟩
    · rw [empty_union]
      exact fun a ha e h => leftOf_before R V a ha e (yv h)
    · rw [card_empty, zero_add]
      rw [Nat.mul_add, Nat.mul_one] at dig
      omega

/-- Join both payments. No ordering assumption is needed on positions within
either group of new marks. Red coordinates that coincide with black may be dropped. -/
theorem Safe.step {b h : ℕ} {B R V N M T : Finset α}
    (ok : Safe b h B R) (r : R.card.size ≤ h)
    (vb : V ⊆ B) (tr : T ⊆ R) (cn : N.card ≤ b) (cm : M.card ≤ b)
    (l : EndRule b B R V N T) (u : EndRule (α := αᵒᵈ) b B R V M T) :
    Safe b h (V ∪ N ∪ M) T := by
  intro X hx hne L hl U hu bl bu
  let Y := X ∩ V
  have yv : Y ⊆ V := inter_subset_right
  have yx : Y ⊆ X := inter_subset_left
  have sub : X ⊆ Y ∪ (X ∩ N) ∪ (X ∩ M) := by
    intro a ha
    rcases mem_union.mp (hx ha) with hh | hh
    · rcases mem_union.mp hh with hv | hn
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_inter.mpr ⟨ha,hv⟩))))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_inter.mpr ⟨ha,hn⟩))))
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨ha,hh⟩))
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have nn := (card_le_card (show X ∩ N ⊆ N from inter_subset_right)).trans cn
  have mm := (card_le_card (show X ∩ M ⊆ M from inter_subset_right)).trans cm
  rcases Y.eq_empty_or_nonempty with he | hy
  · have yy : Y.card = 0 := card_eq_zero.mpr he
    exact Safe.thin ((Nat.size_le_size (card_le_card tr)).trans r)
      (show X.card ≤ 2*b by omega) X (fun _ k => k) hne L hl U hu bl bu
  obtain ⟨D,db,dv,A,ar,ad,cp⟩ := payment l tr hy yv yx inter_subset_right
    inter_subset_left nn hl bl
  obtain ⟨E,eb,ev,F,fr,fe,dp⟩ := payment (α := αᵒᵈ) u tr hy yv yx
    inter_subset_right inter_subset_left mm hu bu.swap
  have ve : Before V E := fun v hv e he => ev e he v hv
  have ef : Before (α := α) (E ∪ Y) F := fun v hv e he => fe e he v hv
  have sub' : D ∪ Y ∪ E ⊆ B :=
    union_subset (union_subset db (Subset.trans yv vb)) eb
  obtain ⟨a,ha⟩ := hy
  have aa : a ∈ D ∪ Y ∪ E := mem_union.mpr (.inl (mem_union.mpr (.inr ha)))
  have ady : a ∈ D ∪ Y := mem_union.mpr (.inr ha)
  have aey : a ∈ E ∪ Y := mem_union.mpr (.inr ha)
  have dy : Before D Y := fun v hv y ey => dv v hv y (yv ey)
  have de : Before (D ∪ Y) E := by
    intro v hv e he
    rcases mem_union.mp hv with o | o
    · exact (dv v o a (yv ha)).trans (ve a (yv ha) e he)
    · exact ve v (yv o) e he
  have hb : Before A (D ∪ Y ∪ E) :=
    ad.pair fun v hv e he => (ad v hv a ady).trans (ve a (yv ha) e he)
  have hc : Before (D ∪ Y ∪ E) F := by
    intro v hv f hf
    rcases mem_union.mp hv with o | o
    · rcases mem_union.mp o with p | p
      · exact (dv v p a (yv ha)).trans (ef a aey f hf)
      · exact ef v (mem_union.mpr (.inr p)) f hf
    · exact ef v (mem_union.mpr (.inl o)) f hf
  have big := ok _ sub' ⟨a,aa⟩ _ ar _ fr hb hc
  rw [card_union_of_disjoint de.disj, card_union_of_disjoint dy.disj] at big
  change (X ∩ M).card + b * U.card.size ≤ (@Finset.card α E) + b * (@Finset.card α F).size at dp
  omega

end Guillotine
