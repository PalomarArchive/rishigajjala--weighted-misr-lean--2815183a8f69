module

public import Guillotine.LineIntervals

@[expose] public section

/-!
# One separating height per horizontal span

The child's side of the row is needed only for pairs that overlap
horizontally. It follows from the order of the two given heights.
-/
noncomputable section
namespace Guillotine.Line
open Finset
open scoped Classical

def crossed (C : Finset Rect) (t : ℝ) := C.filter fun q => q.y.Hit t

def Level (B P : Finset Rect) (I : Iv) (z : ℝ) : Prop :=
  ∀ b ∈ B, ∀ p ∈ P, b.x.Meets I → p.x.Meets I → Between b.y p.y z

structure View (B P : Finset Rect) where
  span : Rect → Iv
  cut : Iv → ℝ
  valid : ∀ a ∈ B, Span B P (span a)
  contains : ∀ a ∈ B, a.x.Inside (span a)
  split : ∀ a ∈ B, Level B P (span a) (cut (span a))

variable {B C P : Finset Rect} {t z : ℝ} {a p : Rect} {I : Iv}

lemma crossed_flat (s : Sep C) (t : ℝ) : Flat (crossed C t) := by
  intro a ha p hp ne
  obtain ⟨ac,at'⟩ := mem_filter.mp ha
  obtain ⟨pc,pt⟩ := mem_filter.mp hp
  exact (s.packing _ ac _ pc ne).x (at'.meets pt)

private lemma level_exists (v : Local B C) (t : ℝ) (I : Iv) :
    ∃ z : ℝ, Span B (crossed C t) I → Level B (crossed C t) I z := by
  obtain ⟨s,row⟩ := v.row
  let D := B.filter fun b => b.x.Meets I
  by_cases ne : D.Nonempty
  · rcases le_total s t with st | ts
    · obtain ⟨u,hu,upper⟩ := D.exists_max_image (fun b => b.y.r) ne
      obtain ⟨ub,ui⟩ := mem_filter.mp hu
      refine ⟨u.y.r,?_⟩
      intro h b hb p hp bi pi
      obtain ⟨pc,pt⟩ := mem_filter.mp hp
      have e := (v.miss _ ub _ pc).y (h.complete _ ub _ hp ui pi)
      have lt := (row _ ub).1.trans (st.trans_lt pt.2)
      exact .inl ⟨upper _ (mem_filter.mpr ⟨hb,bi⟩),e.resolve_right lt.not_ge⟩
    obtain ⟨u,hu,lower⟩ := D.exists_min_image (fun b => b.y.l) ne
    obtain ⟨ub,ui⟩ := mem_filter.mp hu
    refine ⟨u.y.l,?_⟩
    intro h b hb p hp bi pi
    obtain ⟨pc,pt⟩ := mem_filter.mp hp
    have e := (v.miss _ ub _ pc).y (h.complete _ ub _ hp ui pi)
    have lt := pt.1.trans (ts.trans_lt (row _ ub).2)
    exact .inr ⟨e.resolve_left lt.not_ge,lower _ (mem_filter.mpr ⟨hb,bi⟩)⟩
  exact ⟨0,fun _ _ hb _ _ bi _ => (ne ⟨_,mem_filter.mpr ⟨hb,bi⟩⟩).elim⟩

lemma view_exists (v : Local B C) (t : ℝ)
    (stars : AtMostOne B (crossed C t) ∨ AtMostOne (crossed C t) B) :
    Nonempty (View B (crossed C t)) := by
  have regions : ∀ a : Rect, ∃ I : Iv, a ∈ B → Span B (crossed C t) I ∧ a.x.Inside I := by
    intro a
    by_cases ha : a ∈ B
    · obtain ⟨I,g⟩ := span_exists v.isFlat (crossed_flat v.sep t) stars ha
      exact ⟨I,fun _ => g⟩
    exact ⟨a.x,fun h => (ha h).elim⟩
  obtain ⟨span,hs⟩ := Classical.skolem.mp regions
  obtain ⟨cut,hc⟩ := Classical.skolem.mp (level_exists v t)
  exact ⟨span,cut,fun a ha => (hs _ ha).1,fun a ha => (hs _ ha).2,
    fun a ha => hc _ (hs _ ha).1⟩

namespace View
variable (V : View B P)

def edges : Finset ℝ :=
  B.image (fun a => (V.span a).l) ∪ B.image (fun a => (V.span a).r)

def levels (z : ℝ) : Finset ℝ :=
  (B.filter fun a => (V.span a).Hit z).image fun a => V.cut (V.span a)

lemma edge_count : V.edges.card ≤ 2 * B.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma level_count (z : ℝ) : (V.levels z).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨ab,az⟩ := mem_filter.mp ha
  obtain ⟨bb,bz⟩ := mem_filter.mp hb
  exact congrArg V.cut ((V.valid _ ab).eq (V.valid _ bb) (az.meets bz))

lemma left (h : a ∈ B) : (V.span a).l ∈ V.edges :=
  mem_union_left _ (mem_image_of_mem (fun a => (V.span a).l) h)

lemma right (h : a ∈ B) : (V.span a).r ∈ V.edges :=
  mem_union_right _ (mem_image_of_mem (fun a => (V.span a).r) h)

lemma clean (h : a ∈ B ∪ P) (e : z ∈ V.edges) : ¬a.x.Hit z := by
  rcases mem_union.mp e with e | e
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp e
    exact (V.valid _ hb).left h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp e
  exact (V.valid _ hb).right h

lemma level_mem (h : a ∈ B) (e : (V.span a).Hit z) :
    V.cut (V.span a) ∈ V.levels z :=
  mem_image_of_mem (fun a => V.cut (V.span a)) (mem_filter.mpr ⟨h,e⟩)

end View
end Guillotine.Line
