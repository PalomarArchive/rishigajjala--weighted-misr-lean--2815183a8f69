module

public import Faces.Challenge
public import Library.Grid

@[expose] public section

/-! Elementary geometry of integer cells and rectangular blocks. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


def pair (a : Bool) (u v : ℤ) : Cell := if a then (v,u) else (u,v)

@[simp] theorem pair_false (u v : ℤ) : pair false u v = (u,v) := rfl
@[simp] theorem pair_true (u v : ℤ) : pair true u v = (v,u) := rfl
@[simp] theorem axis_false (p : Cell) : axis p false = p.1 := rfl
@[simp] theorem axis_true (p : Cell) : axis p true = p.2 := rfl

@[simp] theorem axis_pair (a : Bool) (u v : ℤ) : axis (pair a u v) a = u := by
  cases a <;> rfl
@[simp] theorem axis_pair_other (a : Bool) (u v : ℤ) : axis (pair a u v) (!a) = v := by
  cases a <;> rfl
@[simp] theorem pair_axis (a : Bool) (p : Cell) : pair a (axis p a) (axis p (!a)) = p := by
  cases a <;> rfl

theorem cases_axis (a : Bool) (P : Bool → Prop) (h : P a) (h' : P (!a)) : ∀ b, P b := by
  intro b
  cases a <;> cases b <;> first | exact h | exact h'

theorem same_of_axes (a : Bool) (h : axis p a = axis q a)
    (h' : axis p (!a) = axis q (!a)) : p = q := by
  calc
    p = pair a (axis p a) (axis p (!a)) := (pair_axis a _).symm
    _ = q := by rw [h,h',pair_axis]

theorem Near.refl (p : Cell) : Near p p := by unfold Near; omega
theorem Near.symm (h : Near p q) : Near q p := ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
theorem Near.ax (h : Near p q) (a : Bool) : axis p a ≤ axis q a + 1 ∧
    axis q a ≤ axis p a + 1 := by
  cases a
  exact ⟨h.1,h.2.1⟩
  exact h.2.2

theorem near_of_axes (h : ∀ a, axis p a ≤ axis q a + 1 ∧ axis q a ≤ axis p a + 1) :
    Near p q := ⟨(h false).1,(h false).2,h true⟩

theorem Step.symm (h : Step p q) : Step q p := ⟨h.1.symm,h.2.elim (Or.inl ∘ Eq.symm)
  (Or.inr ∘ Eq.symm)⟩

theorem step_pair (a : Bool) (u v : ℤ) : Step (pair a u v) (pair a (u+1) v) := by
  cases a <;> simp [Step,Near] <;> omega

theorem block_iff (D : Plane) (i : ℕ) (p : Cell) :
    InBlock D i p ↔ left D i false ≤ p.1 ∧ p.1 < right D i false ∧
      left D i true ≤ p.2 ∧ p.2 < right D i true :=
  ⟨fun h => ⟨(h false).1,(h false).2,h true⟩,
    fun h => cases_axis false _ ⟨h.1,h.2.1⟩ h.2.2⟩

theorem block_pair (D : Plane) (i : ℕ) (a : Bool) (u v : ℤ) :
    InBlock D i (pair a u v) ↔ left D i a ≤ u ∧ u < right D i a ∧
      left D i (!a) ≤ v ∧ v < right D i (!a) := by
  constructor
  · intro h
    have h1 := h a
    have h2 := h (!a)
    rw [axis_pair] at h1
    rw [axis_pair_other] at h2
    exact ⟨h1.1,h1.2,h2⟩
  · intro h
    apply cases_axis a
    · rw [axis_pair]
      exact ⟨h.1,h.2.1⟩
    · rw [axis_pair_other]
      exact h.2.2

theorem block_exists (hi : Eligible D i) : ∃ p, InBlock D i p :=
  ⟨(left D i false,left D i true), (block_iff ..).2
    ⟨le_rfl,size_pos hi false,le_rfl,size_pos hi true⟩⟩

theorem block_congr (h : SameBlock D i j) (p : Cell) :
    InBlock D i p ↔ InBlock D j p := by
  simp only [InBlock,(h _).1,(h _).2]

theorem contact_symm (h : Contact D i j) : Contact D j i := fun a => (h a).symm

theorem meets_symm (h : Meets D i j) : Meets D j i := by
  intro a
  obtain ⟨z,hz⟩ := h a
  exact ⟨z,hz.symm⟩

theorem meets_self (D : Plane) (i : ℕ) : Meets D i i := by
  intro a
  obtain ⟨x,hx⟩ := exists_between (D.rect i a).positive
  exact ⟨x,hx,hx⟩

theorem not_eq_of_miss (h : ¬ Meets D i j) : i ≠ j := by
  rintro rfl
  exact h (meets_self _ _)

theorem block_meets (hp : InBlock D i p) (hq : InBlock D j p) : Meets D i j :=
  meet_of_overlap fun a => ⟨(hp a).1.trans_lt (hq a).2,(hq a).1.trans_lt (hp a).2⟩

theorem packed_unique (hp : Packed D I) (hi : i ∈ I) (hj : j ∈ I)
    (vi : InBlock D i p) (vj : InBlock D j p) : i = j := by
  by_contra ne
  exact hp _ hi _ hj ne (block_meets vi vj)

theorem packed_mono (hp : Packed D I) (h : J ⊆ I) : Packed D J :=
  fun _ hi _ hj => hp _ (h hi) _ (h hj)

theorem packed_union_miss (hp : Packed D (I ∪ J)) (hi : i ∈ I) (hj : j ∈ J)
    (hij : i ≠ j) : ¬ Meets D i j :=
  hp _ (mem_union_left _ hi) _ (mem_union_right _ hj) hij

theorem contact_of_near (hi : InBlock D i p) (hj : InBlock D j q)
    (h : Near p q) : Contact D i j := by
  intro a
  have := h.ax a
  have := hi a
  have := hj a
  omega

theorem contact_touch (hi : InBlock D i p) (h : TouchCell D j p) : Contact D i j := by
  obtain ⟨q,hj,hq⟩ := h
  exact contact_of_near hi hj hq.symm

theorem touch_iff (hi : Eligible D i) (p : Cell) :
    TouchCell D i p ↔ ∀ a, left D i a - 1 ≤ axis p a ∧ axis p a ≤ right D i a := by
  constructor
  · rintro ⟨q,hq,hn⟩ a
    have := hn.ax a
    have := hq a
    omega
  · intro hp
    let f (a : Bool) := max (left D i a) (min (axis p a) (right D i a - 1))
    let q := (f false,f true)
    have eq (a : Bool) : axis q a = f a := by cases a <;> rfl
    refine ⟨q,fun a => ?_,near_of_axes fun a => ?_⟩
    · rw [eq]
      dsimp only [f]
      have := size_pos hi a
      omega
    · rw [eq]
      dsimp only [f]
      have := hp a
      omega

theorem touch_of_contact (hi : Eligible D i) (hj : Eligible D j) (h : Contact D i j) :
    ∃ p, InBlock D i p ∧ TouchCell D j p := by
  let f (a : Bool) := max (left D i a) (left D j a - 1)
  let p := (f false,f true)
  have eq (a : Bool) : axis p a = f a := by cases a <;> rfl
  refine ⟨p,fun a => ?_,(touch_iff hj _).2 fun a => ?_⟩
  · rw [eq]
    dsimp only [f]
    have := size_pos hi a
    have := h a
    omega
  · rw [eq]
    dsimp only [f]
    have := size_pos hj a
    have := h a
    omega

theorem side_toward {d : Direction} (ha : Eligible D i) (hx : Eligible D j)
    (hm : ¬ Meets D i j) (hb : InBlock D j p) (hs : AtSide D i d p) :
    SideToward D i j d := by
  have hh : left D i (!d.1) < right D j (!d.1) ∧ left D j (!d.1) < right D i (!d.1) :=
    ⟨hs.2.1.trans_lt (hb _).2,(hb _).1.trans_lt hs.2.2⟩
  have no : ¬ (left D i d.1 < right D j d.1 ∧ left D j d.1 < right D i d.1) :=
    fun h => hm (meet_of_overlap (cases_axis d.1 _ h hh))
  have a := size_pos ha d.1
  have x := size_pos hx d.1
  have q := hb d.1
  have y := hs.1
  unfold SideToward
  split_ifs with f
  · rw [ite_eq_left f] at y
    exact ⟨by omega,hh.symm⟩
  · rw [ite_eq_right f] at y
    exact ⟨by omega,hh⟩

theorem incomingTheorem : IncomingTheorem := by
  intro D B a d i ha hi hm hs hin h hc
  obtain ⟨p,hp,hq⟩ := touch_of_contact hi ha (contact_symm hc)
  apply side_toward ha hi hm hp
  apply (hs a d hin).2 p hq
  rcases h with h|⟨E,hE,h⟩
  · exact Or.inl ⟨i,h,hp⟩
  · exact Or.inr ⟨E,hE,h p hp⟩

end Faces
