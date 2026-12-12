module

public import Guillotine.ForestAxis

@[expose] public section

/-!
# Root boxes inside the span of the current unassigned family

Rather than retain all earlier sheet walls, it suffices to bound each
root box by the four extrema of the remaining original rectangles.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace ForestProof
variable {k : ℕ} {d : Bool} {U V S T A B C D : Family} {a b q : Rect}
variable {w v z : Wall} {p t : ℝ}

/-- No wall of the box extends beyond all the current rectangles. -/
def Tight (U : Family) (q : Rect) : Prop :=
  ∀ w, ∃ a ∈ U, (edge w a).l ≤ (edge w q).l

theorem Tight.mono (h : Tight U q) (s : U ⊆ V) : Tight V q := by
  intro w
  obtain ⟨a,ha,e⟩ := h w
  exact ⟨a,s ha,e⟩

theorem Tight.low (h : Tight U q) (k : ∀ a ∈ U, p ≤ (edge w a).l) :
    p ≤ (edge w q).l := by
  obtain ⟨a,ha,e⟩ := h w
  exact (k _ ha).trans e

theorem Tight.high (h : Tight U q) (k : ∀ a ∈ U, (edge w a).r ≤ p) :
    (edge w q).r ≤ p := by
  obtain ⟨a,ha,e⟩ := h (opp w)
  simp only [opp_left,neg_le_neg_iff] at e
  exact e.trans (k _ ha)

theorem Tight.inside (h : Tight U q) (k : ∀ b ∈ U, (edge w b).Inside (edge w a)) :
    (edge w q).Inside (edge w a) :=
  ⟨h.low (fun _ e => (k _ e).1),h.high (fun _ e => (k _ e).2)⟩

theorem enclose (h : U.Nonempty) :
    ∃ q, Tight U q ∧ ∀ a ∈ U, a.Within q := by
  obtain ⟨l,hl,L⟩ := U.exists_min_image (fun a => a.x.l) h
  obtain ⟨r,hr,R⟩ := U.exists_max_image (fun a => a.x.r) h
  obtain ⟨b,hb,B⟩ := U.exists_min_image (fun a => a.y.l) h
  obtain ⟨t,ht,T⟩ := U.exists_max_image (fun a => a.y.r) h
  let q : Rect := ⟨⟨l.x.l,r.x.r,l.x.pos.trans_le (R l hl)⟩,
    ⟨b.y.l,t.y.r,b.y.pos.trans_le (T b hb)⟩⟩
  refine ⟨q,?_,fun a ha => ⟨⟨L a ha,R a ha⟩,B a ha,T a ha⟩⟩
  rintro ⟨d,e⟩
  cases d <;> cases e
  · exact ⟨b,hb,le_rfl⟩
  · exact ⟨t,ht,le_rfl⟩
  · exact ⟨l,hl,le_rfl⟩
  · exact ⟨r,hr,le_rfl⟩

theorem split_tight (h : SplitAt (edge w) p U V)
    (hl : ∀ q ∈ S, Tight U q) (hr : ∀ q ∈ T, Tight V q) :
    SplitAt (edge w) p S T :=
  ⟨fun q hq => (hl q hq).high h.1,fun q hq => (hr q hq).low h.2⟩

theorem split_disjoint (h : SplitAt (edge w) p U V) (ha : a ∈ V) : a ∉ U := by
  intro m
  exact not_lt_of_ge ((h.1 _ m).trans (h.2 _ ha)) (edge w a).pos

end ForestProof
end Guillotine
