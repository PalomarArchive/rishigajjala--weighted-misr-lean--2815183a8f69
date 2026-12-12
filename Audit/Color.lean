module

public import Audit.Slicing

@[expose] public section

/-! Transfer the partition theorem to labelled inputs and express the
iterated logarithm by its exact base-two thresholds. -/
noncomputable section
namespace Article
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false
open Guillotine.ClosedGrid (embed pull_sep image_packing injective)

lemma threshold : Star Guillotine.logStar := by
  intro n t
  have e : tower t = Guillotine.tower t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun x : ℕ => 2^x) ih
  rw [e]
  exact Guillotine.logStar_le

lemma colors :
    ∃ D : ℕ, ∀ C : ℕ, D ≤ C → ∀ F, Valid interior F → Packing interior F F.ids →
      Partition F (C * (1 + Guillotine.logStar F.ids.card)) := by
  obtain ⟨_,⟨D,_,color,_,_⟩,_⟩ := Guillotine.logStarCertified
  refine ⟨D,?_⟩
  intro C h F v p
  let f := embed F.ids (encode interior F)
  have q := (packed_iff v).mpr p
  have inj : Set.InjOn f ↑F.ids := injective q
  have card : (F.ids.image f).card = F.ids.card := card_image_of_injOn inj
  obtain ⟨paint,hp⟩ := color (F.ids.image f) (image_packing q)
  have bound : D * (1 + Guillotine.logStar (F.ids.image f).card) ≤
      C * (1 + Guillotine.logStar F.ids.card) := by
    rw [card]
    exact Nat.mul_le_mul_right _ h
  let b := fun i : ℕ => Fin.castLE bound (paint (f i))
  refine ⟨b,?_⟩
  intro j
  let U := F.ids.filter (fun i => b i = j)
  have u : U ⊆ F.ids := filter_subset _ _
  rcases U.eq_empty_or_nonempty with e|ne
  · change Slices boundary F U
    rw [e]
    exact .leaf (by simp)
  obtain ⟨x,hx⟩ := ne
  apply of_strict v u
  apply pull_sep u (inj.mono (fun _ z => u z))
  refine (hp (paint (f x))).sub ?_
  intro A m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  have eq : b i = b x := (mem_filter.mp hi).2.trans (mem_filter.mp hx).2.symm
  exact mem_filter.mpr ⟨mem_image_of_mem _ (u hi),Fin.ext (congrArg (fun k : Fin (C * (1 + Guillotine.logStar F.ids.card)) => k.val) eq)⟩

end Article
