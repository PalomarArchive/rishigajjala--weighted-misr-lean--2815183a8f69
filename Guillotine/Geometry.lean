module

public import GuillotineStatement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical
variable {I J K : Iv} {p q : ℝ} {A D Q : Rect} {S T : Finset Rect}

lemma Iv.Inside.refl (I : Iv) : I.Inside I := ⟨le_rfl,le_rfl⟩
lemma Iv.Inside.trans (a : I.Inside J) (b : J.Inside K) : I.Inside K :=
  ⟨b.1.trans a.1, a.2.trans b.2⟩
lemma Iv.Hit.up (a : I.Hit p) (b : I.Inside J) : J.Hit p :=
  ⟨b.1.trans_lt a.1,a.2.trans_le b.2⟩
lemma Iv.Meets.swap (u : I.Meets J) : J.Meets I := ⟨u.2,u.1⟩
lemma Iv.Meets.near (u : I.Meets J) : ¬I.Away J := by
  intro h
  exact h.elim (not_le.mpr u.2) (not_le.mpr u.1)
lemma Iv.Meets.up (u : I.Meets J) (v : J.Inside K) : I.Meets K :=
  ⟨u.1.trans_le v.2,v.1.trans_lt u.2⟩
lemma Iv.Hit.meets (a : I.Hit p) (b : J.Hit p) : I.Meets J :=
  ⟨a.1.trans b.2,b.1.trans a.2⟩
lemma Iv.Away.swap (u : I.Away J) : J.Away I := u.symm
lemma Iv.Away.sub (a : I.Away J) (b : K.Inside I) : K.Away J :=
  a.imp (b.2.trans ·) (·.trans b.1)
lemma Iv.Inside.meets (u : I.Inside J) : I.Meets J :=
  ⟨I.pos.trans_le u.2,u.1.trans_lt I.pos⟩
lemma Iv.notAway (u : ¬ I.Away J) : I.Meets J :=
  ⟨lt_of_not_ge fun h => u (.inr h),lt_of_not_ge fun h => u (.inl h)⟩
lemma Iv.notMeet (u : ¬ I.Meets J) : I.Away J := by_contra fun h => u (Iv.notAway h)

lemma Rect.Within.refl (Q : Rect) : Q.Within Q := ⟨Iv.Inside.refl _,Iv.Inside.refl _⟩
lemma Rect.Within.trans (h : A.Within D) (g : D.Within Q) : A.Within Q :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩
lemma Rect.Apart.swap (h : A.Apart Q) : Q.Apart A :=
  h.imp Iv.Away.swap Iv.Away.swap
lemma Rect.Apart.sub (h : A.Apart Q) (b : D.Within A) : D.Apart Q :=
  h.imp (·.sub b.1) (·.sub b.2)
lemma Rect.Apart.notWithin (h : A.Apart Q) : ¬A.Within Q :=
  fun e => h.elim (e.1.meets.near) (e.2.meets.near)
lemma Rect.Apart.y (h : A.Apart Q) (e : A.x.Meets Q.x) : A.y.Away Q.y :=
  h.resolve_left e.near
lemma Rect.Apart.x (h : A.Apart Q) (e : A.y.Meets Q.y) : A.x.Away Q.x :=
  h.resolve_right e.near
lemma Packing.sub (h : Packing S) (e : T ⊆ S) : Packing T :=
  fun a ha b hb => h a (e ha) b (e hb)

/-- Directional lemma for joining sets on opposite sides of a cut. -/
lemma split_apart {f : Rect → Iv} {z : ℝ} (c : SplitAt f z S T)
    (a : A ∈ S) (b : D ∈ T) : (f A).Away (f D) := Or.inl ((c.1 _ a).trans (c.2 _ b))
lemma Sep.packing (h : Sep S) : Packing S := by
  induction h with
  | leaf sm =>
    intro a ha b hb ne
    exact False.elim (ne (card_le_one.mp sm a ha b hb))
  | vertical _ c _ _ l r =>
    intro a ha b hb ne
    rcases mem_union.mp ha with la|ra <;> rcases mem_union.mp hb with lb|rb
    · exact l _ la _ lb ne
    · exact Or.inl (split_apart c la rb)
    · exact Or.inl (split_apart c lb ra).swap
    · exact r _ ra _ rb ne
  | horizontal _ c _ _ l r =>
    intro a ha b hb ne
    rcases mem_union.mp ha with la|ra <;> rcases mem_union.mp hb with lb|rb
    · exact l _ la _ lb ne
    · exact Or.inr (split_apart c la rb)
    · exact Or.inr (split_apart c lb ra).swap
    · exact r _ ra _ rb ne

lemma Sep.empty : Sep ∅ := Sep.leaf (by simp)
lemma Sep.single (A : Rect) : Sep {A} := Sep.leaf (by simp)
lemma Sep.sub (h : Sep S) (e : T ⊆ S) : Sep T := by
  induction h generalizing T with
  | leaf sm => exact Sep.leaf ((card_le_card e).trans sm)
  | @vertical U V t c _ _ l r =>
    have eq : T = (T ∩ U) ∪ (T ∩ V) := by
      ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun g => (mem_union.mp (e g)).imp (And.intro g) (And.intro g),
             fun g => g.elim And.left And.left⟩
    rw [eq]
    exact Sep.vertical t ⟨fun _ g => c.1 _ (mem_inter.mp g).2,
      fun _ g => c.2 _ (mem_inter.mp g).2⟩ (l inter_subset_right) (r inter_subset_right)
  | @horizontal U V t c _ _ l r =>
    have eq : T = (T ∩ U) ∪ (T ∩ V) := by
      ext x
      simp only [mem_union,mem_inter]
      exact ⟨fun g => (mem_union.mp (e g)).imp (And.intro g) (And.intro g),
             fun g => g.elim And.left And.left⟩
    rw [eq]
    exact Sep.horizontal t ⟨fun _ g => c.1 _ (mem_inter.mp g).2,
      fun _ g => c.2 _ (mem_inter.mp g).2⟩ (l inter_subset_right) (r inter_subset_right)

def Stored (C : Finset Rect) (F : Rect → Finset Rect) : Prop :=
  ∀ Q ∈ C, ∀ A ∈ F Q, A.Within Q

lemma Stored.sub {C C' : Finset Rect} {F : Rect → Finset Rect}
    (h : Stored C F) (e : C' ⊆ C) : Stored C' F :=
  fun Q hQ => h Q (e hQ)

lemma Sep.compose {C : Finset Rect} {F : Rect → Finset Rect}
    (s : Sep C) (w : Stored C F) (g : ∀ q ∈ C, Sep (F q)) : Sep (C.biUnion F) := by
  induction s with
  | @leaf C sm =>
    rcases C.eq_empty_or_nonempty with h|h
    · simpa [h] using Sep.empty
    obtain ⟨q,hq⟩ := h
    apply (g q hq).sub
    exact biUnion_subset.mpr fun a ha => by rw [card_le_one.mp sm a ha q hq]
  | @vertical U V t c _ _ l r =>
    rw [union_biUnion]
    apply Sep.vertical t
    · constructor
      · intro a ha
        obtain ⟨q,u,v⟩ := mem_biUnion.mp ha
        exact (w _ (mem_union_left _ u) a v).1.2.trans (c.1 _ u)
      · intro a ha
        obtain ⟨q,u,v⟩ := mem_biUnion.mp ha
        exact (c.2 _ u).trans (w _ (mem_union_right _ u) a v).1.1
    · exact l (w.sub subset_union_left) (fun q e => g q (mem_union_left _ e))
    · exact r (w.sub subset_union_right) (fun q e => g q (mem_union_right _ e))
  | @horizontal U V t c _ _ l r =>
    rw [union_biUnion]
    apply Sep.horizontal t
    · constructor
      · intro a ha
        obtain ⟨q,u,v⟩ := mem_biUnion.mp ha
        exact (w _ (mem_union_left _ u) a v).2.2.trans (c.1 _ u)
      · intro a ha
        obtain ⟨q,u,v⟩ := mem_biUnion.mp ha
        exact (c.2 _ u).trans (w _ (mem_union_right _ u) a v).2.1
    · exact l (w.sub subset_union_left) (fun q e => g q (mem_union_left _ e))
    · exact r (w.sub subset_union_right) (fun q e => g q (mem_union_right _ e))

end Guillotine
