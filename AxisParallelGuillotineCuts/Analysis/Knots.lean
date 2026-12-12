module

public import AxisParallelGuillotineCuts.Analysis.Transport
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section

/-- Fix a half-line and scale distances above its endpoint by a positive factor. -/
def stretchFrom (a t x : ℝ) : ℝ :=
  if x ≤ a then x else a + t * (x-a)

private lemma stretch_le {a t x : ℝ} (ht : 0 < t) : stretchFrom a t x ≤ a ↔ x ≤ a := by
  by_cases hx : x ≤ a
  · simp [stretchFrom,hx]
  · have hp : 0 < t * (x-a) := mul_pos ht (sub_pos.mpr (lt_of_not_ge hx))
    simp [stretchFrom,hx]
    linarith

lemma stretch_strict (a t : ℝ) (ht : 0 < t) : StrictMono (stretchFrom a t) := by
  intro x y xy
  by_cases hy : y ≤ a
  · have hx := xy.le.trans hy
    simpa [stretchFrom,hx,hy] using xy
  by_cases hx : x ≤ a
  · exact lt_of_le_of_lt (by simp [stretchFrom,hx])
      (lt_of_not_ge (fun bad => hy ((stretch_le ht).mp bad)))
  · simp only [stretchFrom, ite_eq_right hx, ite_eq_right hy, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right xy a) ht

lemma stretch_cancel (a t x : ℝ) (ht : 0 < t) :
    stretchFrom a t⁻¹ (stretchFrom a t x) = x := by
  by_cases hx : x ≤ a
  · simp [stretchFrom,hx]
  · have hn : ¬ stretchFrom a t x ≤ a := fun h => hx ((stretch_le ht).mp h)
    rw [stretchFrom, ite_eq_right hn]
    simp [stretchFrom,hx,ht.ne']

def stretchIso (a t : ℝ) (ht : 0 < t) : ℝ ≃o ℝ where
  toFun := stretchFrom a t
  invFun := stretchFrom a t⁻¹
  left_inv x := stretch_cancel a t x ht
  right_inv x := by simpa using stretch_cancel a t⁻¹ x (inv_pos.mpr ht)
  map_rel_iff' := (stretch_strict a t ht).le_iff_le

def shiftIso (t : ℝ) : ℝ ≃o ℝ where
  toFun x := x + t
  invFun y := y - t
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' := by intro a b; change a+t ≤ b+t ↔ a ≤ b; simp

/-- Two finite lists of knots, strictly decreasing in the same order, extend
to one order isomorphism of the real line. Endpoints of all certificate
intervals and both outside bounds may be included in this one construction. -/
theorem interpolate_knots (knots : List (ℝ × ℝ))
    (descending : knots.Pairwise (fun p q => q.1 < p.1 ∧ q.2 < p.2)) :
    ∃ f : ℝ ≃o ℝ, ∀ p ∈ knots, f p.1 = p.2 := by
  induction knots with
  | nil => exact ⟨OrderIso.refl ℝ, by simp⟩
  | cons a bs ih =>
    obtain ⟨ahead,btail⟩ := List.pairwise_cons.mp descending
    obtain ⟨f,hf⟩ := ih btail
    cases bs with
    | nil =>
      refine ⟨shiftIso (a.2-a.1),?_⟩
      intro p hp
      have ep : p = a := by simpa using hp
      subst p
      change a.1 + (a.2 - a.1) = a.2
      ring
    | cons b rest =>
      have fb : f b.1 = b.2 := hf b (by simp)
      have hab := ahead b (by simp)
      have img : b.2 < f a.1 := fb ▸ f.strictMono hab.1
      let t := (a.2-b.2)/(f a.1-b.2)
      have ht : 0 < t := div_pos (sub_pos.mpr hab.2) (sub_pos.mpr img)
      refine ⟨f.trans (stretchIso b.2 t ht),?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · change stretchFrom b.2 t (f _) = _
        rw [stretchFrom,ite_eq_right (not_le_of_gt img)]
        dsimp [t]
        field_simp [ne_of_gt (sub_pos.mpr img)]
        ring
      · change stretchFrom b.2 t (f p.1) = p.2
        rw [hf p hp]
        have below : p.2 ≤ b.2 := by
          rcases List.mem_cons.mp hp with rfl | hp'
          · rfl
          · exact ((List.pairwise_cons.mp btail).1 p hp').2.le
        simp [stretchFrom,below]

end
end AxisParallelGuillotineCuts.Guillotine
