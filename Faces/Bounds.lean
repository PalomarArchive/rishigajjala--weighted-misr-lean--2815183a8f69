module

public import Faces.Pinch
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section

/-! Every cavity is bounded. From a westernmost and an easternmost cell
one obtains two distinct neighbors. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


def bound (D : Plane) (a : Bool) : ℤ := 4 * ((D.anchor a).card : ℤ) + 2

theorem lower_bound (D : Plane) (i : ℕ) (a : Bool) : -2 ≤ left D i a := by
  unfold left lower
  split_ifs <;> omega

theorem upper_bound (D : Plane) (i : ℕ) (a : Bool) : right D i a ≤ bound D a := by
  have h : before (D.anchor a) (D.rect i a).hi ≤ (D.anchor a).card :=
    card_le_card (filter_subset _ _)
  unfold right upper bound
  split_ifs <;> omega

theorem free_out (a : Bool) (h : axis p a < -2 ∨ bound D a ≤ axis p a) :
    Free D I p := by
  intro i hi hp
  have := hp a
  have := lower_bound D i a
  have := upper_bound D i a
  omega

theorem exterior_out (a : Bool) (h : axis p a < -2 ∨ bound D a ≤ axis p a) :
    p ∈ Exterior D I := by
  have h1 : Reach D I (pair a (-3) (-3)) (pair a (axis p a) (-3)) := by
    apply step_segment
    intro z _ _
    exact free_out (!a) (Or.inl (by rw [axis_pair_other]; omega))
  have h2 : Reach D I (pair (!a) (-3) (axis p a)) (pair (!a) (axis p (!a)) (axis p a)) := by
    apply step_segment
    intro z _ _
    apply free_out a
    cases a <;> exact h
  cases a <;> exact h1.trans h2

theorem Cavity.bounds (hE : Cavity D I E) (hp : p ∈ E) (a : Bool) :
    -2 ≤ axis p a ∧ axis p a < bound D a := by
  have ho : ¬ (axis p a < -2 ∨ bound D a ≤ axis p a) :=
    fun h => hE.not_exterior hp (exterior_out a h)
  omega

theorem Cavity.finite (hE : Cavity D I E) : E.Finite := by
  apply ((Set.finite_Icc (-2) (bound D false)).prod
    (Set.finite_Icc (-2) (bound D true))).subset
  intro p hp
  have hx := hE.bounds hp false
  have hy := hE.bounds hp true
  exact ⟨⟨hx.1,hx.2.le⟩,hy.1,hy.2.le⟩

theorem Cavity.minimize (hE : Cavity D I E) (f : Cell → ℤ) :
    ∃ p ∈ E, ∀ q ∈ E, f p ≤ f q := by
  obtain ⟨x,hx⟩ := hE.nonempty
  obtain ⟨p,hp,hm⟩ := exists_min_image hE.finite.toFinset f
    ⟨x,hE.finite.mem_toFinset.mpr hx⟩
  exact ⟨p,hE.finite.mem_toFinset.mp hp, fun q hq => hm q (hE.finite.mem_toFinset.mpr hq)⟩

theorem Cavity.wall (hE : Cavity D I E) (hp : p ∈ E) (hq : q ∉ E) (s : Step p q) :
    ∃ i ∈ I, InBlock D i q :=
  occupied fun h => hq (hE.step hp s h)

theorem Cavity.back (hE : Cavity D I E) (hp : p ∈ E) (a : Bool)
    (h : pair a (axis p a - 1) (axis p (!a)) ∉ E) :
    ∃ i ∈ I, right D i a = axis p a ∧ Borders D i E := by
  let q := pair a (axis p a - 1) (axis p (!a))
  have s : Step p q := by
    dsimp only [q]
    cases a <;> simp [Step,Near] <;> omega
  obtain ⟨i,hi,hq⟩ := hE.wall hp h s
  refine ⟨i,hi,?_,p,hp,q,hq,s.1.symm⟩
  rw [block_pair] at hq
  by_contra ne
  exact hE.free hp _ hi (cases_axis a _ ⟨by omega,by omega⟩ hq.2.2)

theorem Cavity.frame_two (hE : Cavity D I E) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ Borders D i E ∧ Borders D j E := by
  obtain ⟨p,hp,hmin⟩ := hE.minimize Prod.fst
  obtain ⟨q,hq,hmax⟩ := hE.minimize (fun p => -p.1)
  obtain ⟨i,hi,hx,hb⟩ := hE.back hp false (by
    intro h
    have := hmin _ h
    simp only [pair_false,axis_false] at this
    omega)
  have s : Step q (q.1+1,q.2) := step_pair false _ _
  obtain ⟨j,hj,hj'⟩ := hE.wall hq (fun h => by
    have := hmax _ h
    dsimp only at this
    omega) s
  refine ⟨i,hi,j,hj,?_,hb,q,hq,_,hj',s.1.symm⟩
  rintro rfl
  have h1 := hmin _ hq
  have h2 := (hj' false).2
  simp only [axis_false] at h2 hx
  omega

end Faces
