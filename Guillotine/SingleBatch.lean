module

public import Guillotine.LineIntervals

@[expose] public section

/-!
# Two batch boundaries for a singleton

Use f for the coordinate of the prescribed line and g for the other
coordinate. Children hit by that line have disjoint open g projections.
Take the two nearest g boundaries outside the row member, when present.
-/
noncomputable section
namespace Guillotine.Single
open Finset Line
open scoped Classical

structure Axes (f g : Rect → Iv) : Prop where
  inside : ∀ {a q}, a.Within q → (f a).Inside (f q) ∧ (g a).Inside (g q)
  apart : ∀ {a q}, a.Apart q → (f a).Away (f q) ∨ (g a).Away (g q)
  solid : ∀ {S W}, Core S W → Solid f S (f W) ∧ Solid g S (g W)

lemma normal : Axes Rect.x Rect.y :=
  ⟨fun {_ _} h => h,fun {_ _} h => h,fun {_ _} h => ⟨h.x,h.y⟩⟩

lemma swapped : Axes Rect.y Rect.x :=
  ⟨fun {_ _} h => And.symm h,fun {_ _} h => Or.symm h,fun {_ _} h => ⟨h.y,h.x⟩⟩

variable {f g : Rect → Iv} {t : ℝ} {C : Finset Rect} {p q : Rect}

lemma Axes.clear (axes : Axes f g) (pk : Packing C) (hq : q ∈ C) (hit : (f q).Hit t)
    (hp : p ∈ C) (line : (f p).Hit t) :
    ¬ (g p).Hit (g q).l ∧ ¬ (g p).Hit (g q).r := by
  by_cases eq : p = q
  · subst p
    exact ⟨fun z => lt_irrefl _ z.1,fun z => lt_irrefl _ z.2⟩
  have sep := (axes.apart (pk _ hp _ hq eq)).resolve_left (line.meets hit).near
  exact ⟨fun h => (meet_of_left h).near sep,fun h => (meet_of_right h).near sep⟩

lemma two_card (x y : ℝ) : ({x,y} : Finset ℝ).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

lemma Axes.batch (axes : Axes f g) (pk : Packing C) (a : Rect) (t : ℝ) :
    ∃ D : Finset ℝ, D.card ≤ 2 ∧
      ∀ q ∈ C, (f q).Hit t → (g a).Away (g q) →
        ∃ z ∈ D, Between (g a) (g q) z ∧ ∀ p ∈ C, (f p).Hit t → ¬(g p).Hit z := by
  let U := C.filter fun q => (f q).Hit t ∧ (g a).r ≤ (g q).l
  let L := C.filter fun q => (f q).Hit t ∧ (g q).r ≤ (g a).l
  let good := fun z => ∀ p ∈ C, (f p).Hit t → ¬(g p).Hit z
  have upper : ∃ z, ∀ q ∈ U, Between (g a) (g q) z ∧ good z := by
    by_cases ne : U.Nonempty
    · obtain ⟨r,hr,low⟩ := U.exists_min_image (fun r => (g r).l) ne
      obtain ⟨rc,hit,sep⟩ := mem_filter.mp hr
      exact ⟨(g r).l,fun q hq => ⟨.inl ⟨sep,low q hq⟩,
        fun _ hp line => (axes.clear pk rc hit hp line).1⟩⟩
    exact ⟨0,fun q hq => (ne ⟨q,hq⟩).elim⟩
  have lower : ∃ z, ∀ q ∈ L, Between (g a) (g q) z ∧ good z := by
    by_cases ne : L.Nonempty
    · obtain ⟨r,hr,high⟩ := L.exists_max_image (fun r => (g r).r) ne
      obtain ⟨rc,hit,sep⟩ := mem_filter.mp hr
      exact ⟨(g r).r,fun q hq => ⟨.inr ⟨high q hq,sep⟩,
        fun _ hp line => (axes.clear pk rc hit hp line).2⟩⟩
    exact ⟨0,fun q hq => (ne ⟨q,hq⟩).elim⟩
  obtain ⟨u,hu⟩ := upper
  obtain ⟨l,hl⟩ := lower
  refine ⟨{u,l},two_card _ _,?_⟩
  intro q hq hit away
  rcases away with h | h
  · exact ⟨u,mem_insert_self _ _,hu q (mem_filter.mpr ⟨hq,hit,h⟩)⟩
  exact ⟨l,mem_insert_of_mem (mem_singleton_self _),hl q (mem_filter.mpr ⟨hq,hit,h⟩)⟩

end Guillotine.Single
