module

public import Guillotine.Pass
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

namespace Paint
variable {k d c : ℕ} {A B C D S : Finset Rect} {q a : Rect}
  {σ J : Type} {ok : σ → Prop} {allow : σ → Fin c → Rect → Prop}
  {s t : σ} {f : J → Fin c} {U : J → Finset Rect} {X Y : J → Cuts}

/-! Each pair records one coordinate and a color that used it. Repeated
uses of the very same coordinate by the same color need only one tag. -/
abbrev Tags (c : ℕ) := Finset (ℝ × Fin c)

def trace (H : Tags c) (I : Iv) := H.filter fun z => I.Hit z.1
def tint (i : Fin c) (D : Finset ℝ) : Tags c := D.image fun x => (x,i)
def Free (H : Tags c) (i : Fin c) (I : Iv) : Prop :=
  ∀ z ∈ H, z.2 = i → ¬I.Hit z.1

variable {H K : Tags c} {i : Fin c} {L I : Iv} {Z : Finset ℝ}
lemma trace_size (H : Tags c) (I : Iv) : (trace H I).card ≤ H.card := card_filter_le _ _
lemma tint_size (i : Fin c) (D : Finset ℝ) : (tint i D).card ≤ D.card := card_image_le

lemma Free.up (h : Free (trace H I ∪ K) i L) (sub : L.Inside I) :
    Free H i L := by
  intro z m e p
  exact h z (mem_union_left _ (mem_filter.mpr ⟨m,p.up sub⟩)) e p

lemma Free.avoid (h : Free H i I) (sub : tint i Z ⊆ H) : Avoid I Z :=
  fun x m => h (x,i) (sub (mem_image.mpr ⟨x,m,rfl⟩)) rfl

lemma free_of_new (u : i ∉ H.image Prod.snd) (I : Iv) : Free H i I :=
  fun _ m e => False.elim (u (mem_image.mpr ⟨_,m,e⟩))

lemma fresh {n : ℕ} {bad : Finset (Fin c)} (few : bad.card + n ≤ c) :
    ∃ f : Fin n → Fin c, Function.Injective f ∧ ∀ j, f j ∉ bad := by
  let G := univ \ bad
  have e : Fintype.card (Fin n) ≤ Fintype.card G := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (show n ≤ (univ : Finset (Fin c)).card-bad.card by rw [card_fin]; omega).trans
      (le_card_sdiff _ _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨fun j => (f j).val,fun _ _ g => f.injective (Subtype.ext g),
    fun j => (mem_sdiff.mp (f j).property).2⟩

lemma median_tag (H : Tags c) :
    ∃ t : ℝ, ∀ I : Iv, ¬I.Hit t → 2*(trace H I).card ≤ H.card := by
  by_cases ne : H.Nonempty
  · obtain ⟨t,_,a,b⟩ := median_image Prod.fst ne
    refine ⟨t,?_⟩
    intro I miss
    by_cases h : I.r ≤ t
    · have s : trace H I ⊆ H.filter (fun x => x.1 < t) := by
        intro x m
        obtain ⟨hx,_,p⟩ := mem_filter.mp m
        exact mem_filter.mpr ⟨hx,p.trans_le h⟩
      exact (Nat.mul_le_mul_left _ (card_le_card s)).trans a
    · have u : t ≤ I.l := le_of_not_gt fun g => miss ⟨g,lt_of_not_ge h⟩
      have s : trace H I ⊆ H.filter (fun x => t < x.1) := by
        intro x m
        obtain ⟨hx,p,_⟩ := mem_filter.mp m
        exact mem_filter.mpr ⟨hx,u.trans_lt p⟩
      exact (Nat.mul_le_mul_left _ (card_le_card s)).trans b
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨0,by simp [trace]⟩

lemma size3 {α : Type} [DecidableEq α] (U : Fin 3 → Finset α) {n : ℕ}
    (h : ∀ j, (U j).card ≤ n) : (univ.biUnion U).card ≤ 3 * n := by
  apply card_biUnion_le.trans
  have b := sum_le_sum (s := (univ : Finset (Fin 3))) (f := fun j => (U j).card)
    (g := fun _ => n) (fun j _ => h j)
  simpa [sum_const,card_fin,smul_eq_mul] using b

lemma avoid_of_subset {U V : Finset ℝ} (h : Avoid I V) (sub : U ⊆ V) : Avoid I U :=
  fun x m => h x (sub m)

lemma avoid_union {U V : Finset ℝ} (a : Avoid I U) (b : Avoid I V) :
    Avoid I (U ∪ V) := by
  intro x m
  exact (mem_union.mp m).elim (a x) (b x)

lemma avoid_parent {B : Finset ℝ} (sub : L.Inside I) (h : Avoid L (inside B I.l I.r)) :
    Avoid L B := by
  intro x m g
  exact h x (mem_filter.mpr ⟨m,g.up sub⟩) g

lemma avoid_sdiff {U V : Finset ℝ} (a : Avoid I U) (b : Avoid I (V \ U)) :
    Avoid I V := by
  intro x m
  by_cases g : x ∈ U
  · exact a _ g
  · exact b _ (mem_sdiff.mpr ⟨m,g⟩)

end Paint

end Guillotine
