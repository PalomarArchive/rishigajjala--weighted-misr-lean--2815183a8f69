module

public import Guillotine.SingleBatch

@[expose] public section

/-!
# Isolating a singleton while protecting a line in either direction

Two row sides and two batch boundaries suffice. Any obstruction has
a filling that crosses a row side. Its child is protected, so a batch
boundary must cross the obstruction in the other direction. Neither
the row member nor any filling can cross that boundary.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
namespace Single

variable {f g : Rect → Iv} {A C S : Finset Rect} {F : Rect → Finset Rect}
  {W a : Rect}

private lemma row_side (axes : Axes f g) (v : Local A C) (w : Stored C F)
    (u : Witness A C F S W) (uniq : ∀ b ∈ A, b = a) (ha : a ∈ A) (hs : a ∈ S) :
    ∃ q ∈ C, ∃ d ∈ F q, d ∈ S ∧ ((f d).Hit (f a).l ∨ (f d).Hit (f a).r) := by
  obtain ⟨along,across⟩ := axes.solid u.toCore
  have narrow : ¬(f W).Inside (f a) := by
    intro big
    have away (z : Rect) (hz : z ∈ S) (ne : z ≠ a) : (g z).Away (g a) := by
      have fmeet := ((along.within _ hz).trans big).meets
      rcases mem_union.mp (u.sub hz) with m | m
      · exact (ne (uniq _ m)).elim
      obtain ⟨q,hq,hf⟩ := mem_biUnion.mp m
      have sep := (v.miss a ha q hq).swap.sub (w _ hq _ hf)
      exact (axes.apart sep).resolve_left fmeet.near
    have ex : ∃ z ∈ S, z ≠ a := by
      obtain ⟨r,hr,d,hd,ne⟩ := one_lt_card.mp u.many
      by_cases eq : r = a
      · exact ⟨d,hd,fun e => ne (eq.trans e.symm)⟩
      exact ⟨r,hr,eq⟩
    obtain ⟨z,hz,ne⟩ := ex
    apply across.noIsolation ⟨a,hs,Iv.Inside.refl _⟩ ⟨z,hz,away _ hz ne⟩
    intro r hr
    by_cases e : r = a
    · exact .inl (e ▸ Iv.Inside.refl _)
    exact .inr (away _ hr e)
  have hit : ∃ d ∈ S, (f d).Hit (f a).l ∨ (f d).Hit (f a).r := by
    rcases (along.within _ hs).meets.endpoint narrow with h | h
    · obtain ⟨d,hd,x⟩ := along.cover _ h
      exact ⟨d,hd,.inl x⟩
    obtain ⟨d,hd,x⟩ := along.cover _ h
    exact ⟨d,hd,.inr x⟩
  obtain ⟨d,hd,side⟩ := hit
  rcases mem_union.mp (u.sub hd) with m | m
  · rw [uniq _ m] at side
    exact (side.elim (fun x => lt_irrefl _ x.1) (fun x => lt_irrefl _ x.2)).elim
  obtain ⟨q,hq,hf⟩ := mem_biUnion.mp m
  exact ⟨q,hq,d,hf,hd,side⟩

def guard (f : Rect → Iv) (t : ℝ) (D : Finset ℝ) : Cuts :=
  fun q => if (f q).Hit t then ∅ else D

lemma direction (axes : Axes f g) (v : Local A C) (small : A.card ≤ 1) (t : ℝ) :
    ∃ X Y : Cuts,
      (∀ F : Rect → Finset Rect, Stored C F → (∀ q ∈ C, Sep (F q)) →
        (∀ q ∈ C, ∀ b ∈ F q, Avoid (f b) (X q) ∧ Avoid (g b) (Y q)) →
        Sep (A ∪ C.biUnion F)) ∧
      ∀ q ∈ C, (X q).card + (Y q).card ≤ 4 ∧
        ((f q).Hit t → X q = ∅ ∧ Y q = ∅) := by
  rcases A.eq_empty_or_nonempty with h | h
  · subst A
    refine ⟨fun _ => ∅,fun _ => ∅,?_,by simp⟩
    intro F w sep _
    rw [empty_union]
    exact v.sep.compose w sep
  obtain ⟨a,ha⟩ := h
  have uniq : ∀ b ∈ A, b = a := fun _ hb => card_le_one_iff.mp small hb ha
  obtain ⟨D,size,batch⟩ := axes.batch v.sep.packing a t
  refine ⟨guard f t {(f a).l,(f a).r},guard f t D,?_,?_⟩
  · intro F w sep avoid
    by_contra fail
    obtain ⟨S,W,u⟩ := getWitness v w sep fail
    obtain ⟨r,hr,rs⟩ := u.active
    have hs : a ∈ S := uniq r hr ▸ rs
    obtain ⟨q,hq,d,hd,ds,side⟩ := row_side axes v w u uniq ha hs
    have prot : (f q).Hit t := by
      by_contra no
      have safe := (avoid q hq d hd).1
      rw [guard,ite_eq_right no] at safe
      exact side.elim (safe _ (mem_insert_self _ _))
        (safe _ (mem_insert_of_mem (mem_singleton_self _)))
    have fit := axes.inside (w q hq d hd)
    have meet := (side.elim Line.meet_of_left Line.meet_of_right).swap.up fit.1
    have away := (axes.apart (v.miss a ha q hq)).resolve_left meet.near
    obtain ⟨z,zD,btw,miss⟩ := batch q hq prot away
    have across := (axes.solid u.toCore).2
    have hit := btw.hit (across.within _ hs) fit.2 (across.within _ ds)
    obtain ⟨b,hb,bz⟩ := across.cover _ hit
    rcases mem_union.mp (u.sub hb) with m | m
    · rw [uniq _ m] at bz
      exact btw.left bz
    obtain ⟨p,hp,bp⟩ := mem_biUnion.mp m
    by_cases line : (f p).Hit t
    · exact miss p hp line (bz.up (axes.inside (w p hp b bp)).2)
    have safe := (avoid p hp b bp).2
    rw [guard,ite_eq_right line] at safe
    exact safe _ zD bz
  intro q _
  by_cases h : (f q).Hit t
  · simp [guard,h]
  simp only [guard,h,false_implies,and_true]
  exact Nat.add_le_add (two_card _ _) size

end Single

end Guillotine
