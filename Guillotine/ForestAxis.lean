module

public import Guillotine.ForestBasic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Four directed wall coordinates

A wall is specified by an axis and an end. Distances increase into
the piece, so the coordinate for the opposite wall is negated. All
cut and containment arguments below apply to every rotation. When
reporting a forest only the axis of its assigning cut matters.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace ForestProof

abbrev Family := Finset Rect
abbrev Wall := Bool × Bool

variable {k : ℕ} {d : Bool} {U V S T A B C D : Family} {a b q : Rect}
variable {w v z : Wall} {p t : ℝ}

/-- When the cutting coordinate is x, exchange the axes to describe a row. -/
def view (d : Bool) (a : Rect) : Rect := if d then a.turn else a

def opp (w : Wall) : Wall := (w.1,!w.2)

def transverse (w : Wall) : Wall := (!w.1,false)

def reflect (I : Iv) : Iv := ⟨-I.r,-I.l,neg_lt_neg I.pos⟩

def edge (w : Wall) (a : Rect) : Iv :=
  if w.2 then reflect (view w.1 a).y else (view w.1 a).y

@[simp] theorem view_view (d : Bool) (a : Rect) : view d (view d a) = a := by
  cases d <;> rfl

@[simp] theorem opp_opp (w : Wall) : opp (opp w) = w := by
  simp [opp]

@[simp] theorem opp_axis (w : Wall) : (opp w).1 = w.1 := rfl

@[simp] theorem opp_ne (w : Wall) : opp w ≠ w := by
  rcases w with ⟨d,e⟩
  cases e <;> simp [opp]

@[simp] theorem ne_opp (w : Wall) : w ≠ opp w := (opp_ne _).symm

theorem trans_axis (w : Wall) : (transverse w).1 ≠ w.1 := by
  cases w with | mk a b => cases a <;> simp [transverse]

@[simp] theorem opp_left (w : Wall) (a : Rect) : (edge (opp w) a).l = -(edge w a).r := by
  rcases w with ⟨d,e⟩
  cases e <;> simp [opp,edge,reflect]

@[simp] theorem opp_right (w : Wall) (a : Rect) : (edge (opp w) a).r = -(edge w a).l := by
  rcases w with ⟨d,e⟩
  cases e <;> simp [opp,edge,reflect]

theorem view_within (d : Bool) (h : a.Within q) : (view d a).Within (view d q) := by
  cases d
  · exact h
  · exact h.symm

theorem view_apart (d : Bool) (h : a.Apart q) : (view d a).Apart (view d q) := by
  cases d
  · exact h
  · exact h.symm

theorem view_pack (d : Bool) (h : Packing A) : Packing (A.image (view d)) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact view_apart d (h a ha b hb (fun e => ne (congrArg _ e)))

theorem view_sep (d : Bool) (h : Sep C) : Sep (C.image (view d)) := by
  cases d
  · change Sep (C.image id)
    rw [image_id]
    exact h
  · exact h.turn

theorem edge_away (w : Wall) (a b : Rect) :
    (edge w a).Away (edge w b) ↔ (view w.1 a).y.Away (view w.1 b).y := by
  rcases w with ⟨d,e⟩
  cases e <;> simp [edge,reflect,Iv.Away,or_comm]

theorem apart_of_edge (w : Wall) (h : (edge w a).Away (edge w b)) : a.Apart b := by
  have e := (edge_away w _ _).mp h
  cases k : w.1 <;> rw [k] at e
  · exact Or.inr e
  · exact Or.inl e

theorem edges_of_apart (h : a.Apart b) (e : v.1 ≠ w.1) :
    (edge w a).Away (edge w b) ∨ (edge v a).Away (edge v b) := by
  rw [edge_away,edge_away]
  cases x : w.1 <;> cases y : v.1 <;> simp only [x,y] at e
  · exact (e rfl).elim
  · exact h.symm
  · exact h
  · exact (e rfl).elim

theorem edge_hit (h : (edge w a).Hit p) :
    (view w.1 a).y.Hit (if w.2 then -p else p) := by
  unfold edge at h
  split_ifs at h ⊢
  · exact ⟨by simpa [reflect] using neg_lt_neg h.2,by simpa [reflect] using neg_lt_neg h.1⟩
  · exact h

theorem cut_sep (w : Wall) (t : ℝ) (c : SplitAt (edge w) t U V)
    (l : Sep U) (r : Sep V) : Sep (U ∪ V) := by
  have join (d : Bool) (x : ℝ) {S T : Family}
      (e : SplitAt (fun a => (view d a).y) x S T) (s : Sep S) (u : Sep T) : Sep (S ∪ T) := by
    cases d
    · exact Sep.horizontal x e s u
    · exact Sep.vertical x e s u
  rcases w with ⟨d,b⟩
  cases b
  · exact join d t c l r
  · rw [union_comm]
    refine join d (-t) ⟨?_,?_⟩ r l
    · intro a ha
      exact (le_neg.mp (c.2 a ha))
    · intro a ha
      exact (neg_le.mp (c.1 a ha))

end ForestProof
end Guillotine
