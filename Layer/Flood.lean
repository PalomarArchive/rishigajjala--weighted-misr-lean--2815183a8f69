module

public import Layer.States

@[expose] public section

/-! A finite implementation of the cell tests. Every relevant component
can be found by at most one propagation round per board cell. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

namespace Grid
variable {p q : Cell} {M : Finset Cell}

def frame (D : Plane) : Finset Cell :=
  Icc (-3 : ℤ) (Faces.bound D false) ×ˢ Icc (-3 : ℤ) (Faces.bound D true)

def clamp (D : Plane) (a : Bool) (z : ℤ) := max (-3) (min z (Faces.bound D a))

def project (D : Plane) (p : Cell) : Cell := (clamp D false p.1,clamp D true p.2)

theorem bound_pos (D : Plane) (a : Bool) : 0 ≤ Faces.bound D a := by
  unfold Faces.bound
  omega

theorem frame_card (grid : ∀ a, (D.anchor a).card ≤ g) : (frame D).card ≤ (4*g+6)^2 := by
  have size (a : Bool) : (Icc (-3 : ℤ) (Faces.bound D a)).card ≤ 4*g+6 := by
    rw [Int.card_Icc,Faces.bound]
    have := grid a
    omega
  rw [frame,card_product,pow_two]
  exact Nat.mul_le_mul (size _) (size _)

theorem mem_frame : p ∈ frame D ↔ ∀ a, -3 ≤ axis p a ∧ axis p a ≤ Faces.bound D a := by
  simp only [frame,mem_product,mem_Icc]
  exact ⟨fun h => cases_axis false _ h.1 h.2,fun h => ⟨h false,h true⟩⟩

theorem home_mem (D : Plane) : home ∈ frame D := by
  apply mem_frame.mpr
  intro a
  have := bound_pos D a
  cases a <;> simp only [axis_false,axis_true,home] <;> omega

theorem axis_project (D : Plane) (p : Cell) (a : Bool) :
    axis (project D p) a = clamp D a (axis p a) := by cases a <;> rfl

theorem project_mem (D : Plane) (p : Cell) : project D p ∈ frame D := by
  apply mem_frame.mpr
  intro a
  rw [axis_project,clamp]
  have := bound_pos D a
  omega

theorem project_id (hp : p ∈ frame D) : project D p = p := by
  have h (a : Bool) : axis (project D p) a = axis p a := by
    rw [axis_project,clamp]
    have := mem_frame.mp hp a
    omega
  exact same_of_axes false (h _) (h _)

theorem project_free (hp : Free D I p) : Free D I (project D p) := by
  by_cases k : p ∈ frame D
  · rw [project_id k]
    exact hp
  rw [mem_frame] at k
  push Not at k
  obtain ⟨a,ha⟩ := k
  apply free_out a
  rw [axis_project,clamp]
  omega

theorem project_step (D : Plane) (hp : Step p q) : Step (project D p) (project D q) := by
  constructor
  · apply near_of_axes
    intro a
    rw [axis_project,axis_project,clamp,clamp]
    have := hp.1.ax a
    omega
  · rcases hp.2 with k|k
    · exact Or.inl (congrArg (clamp D false) k)
    · exact Or.inr (congrArg (clamp D true) k)

theorem near_frame (h : ∀ a, -2 ≤ axis p a ∧ axis p a < Faces.bound D a)
    (hn : Near p q) : q ∈ frame D := by
  apply mem_frame.mpr
  intro a
  have := h a
  have := hn.ax a
  omega

theorem block_near (h : InBlock D i p) (hn : Near p q) : q ∈ frame D :=
  near_frame (fun a => ⟨(lower_bound ..).trans (h a).1,(h a).2.trans_le (upper_bound ..)⟩) hn

theorem cavity_near (he : Cavity D I E) (hp : p ∈ E) (hn : Near p q) : q ∈ frame D :=
  near_frame (he.bounds hp) hn

/-- Reachability by side steps within the framed grid. -/
def advance (D : Plane) (I : IDs) (M : Finset Cell) : Finset Cell :=
  M ∪ (frame D).filter fun q => Free D I q ∧ ∃ p ∈ M, Free D I p ∧ Step p q

def spread (D : Plane) (I : IDs) (p : Cell) : ℕ → Finset Cell
  | 0 => {p}
  | n+1 => advance D I (spread D I p n)

def basin (D : Plane) (I : IDs) (p : Cell) := spread D I p (frame D).card

theorem step_subset (D : Plane) (I : IDs) (p : Cell) (n : ℕ) :
    spread D I p n ⊆ spread D I p (n+1) := by
  rw [spread]
  exact subset_union_left

theorem spread_start (D : Plane) (I : IDs) (p : Cell) (n : ℕ) :
    p ∈ spread D I p n := by
  induction n with
  | zero => exact mem_singleton_self _
  | succ n ih => exact step_subset _ _ _ _ ih

theorem spread_grid (hp : p ∈ frame D) (I : IDs) (n : ℕ) :
    spread D I p n ⊆ frame D := by
  induction n with
  | zero => exact singleton_subset_iff.mpr hp
  | succ n ih => exact union_subset ih (filter_subset _ _)

theorem spread_sound (n : ℕ) (h : q ∈ spread D I p n) : Reach D I p q := by
  induction n generalizing q with
  | zero =>
    have e : q = p := mem_singleton.mp h
    subst q
    exact Reach.refl _ _ _
  | succ n ih =>
    rcases mem_union.mp h with m|m
    · exact ih m
    obtain ⟨_,f,x,hx,u,e⟩ := mem_filter.mp m
    exact (ih hx).trans (step_reach u f e)

theorem growth (n : ℕ) (bad : spread D I p (n+1) ≠ spread D I p n) :
    n+1 ≤ (spread D I p n).card := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    have notEq : spread D I p (n+1) ≠ spread D I p n :=
      fun eq => bad (congrArg (advance D I) eq)
    exact Nat.succ_le_of_lt ((ih notEq).trans_lt
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step_subset _ _ _ _,Ne.symm notEq⟩)))

theorem basin_fixed (hp : p ∈ frame D) (I : IDs) :
    advance D I (basin D I p) = basin D I p := by
  by_contra b
  have h := growth (D := D) (I := I) (p := p) (frame D).card b
  have le := card_le_card (spread_grid hp I (frame D).card)
  omega

theorem reachable (hp : p ∈ frame D) (hq : q ∈ frame D) :
    Reach D I p q ↔ q ∈ basin D I p := by
  refine ⟨fun h => ?_,spread_sound _⟩
  have move (x y : Cell) (fx : Free D I x) (fy : Free D I y) (s : Step x y)
      (m : project D x ∈ basin D I p) : project D y ∈ basin D I p := by
    rw [←basin_fixed hp I]
    exact mem_union_right _ (mem_filter.mpr ⟨project_mem ..,project_free fy,
      project D x,m,project_free fx,project_step D s⟩)
  have transfer := h (fun x => project D x ∈ basin D I p)
    (fun x y a b e => ⟨move _ _ a b e,move _ _ b a e.symm⟩)
  rw [project_id hp,project_id hq] at transfer
  exact transfer.mp (spread_start ..)

end Grid
end Layer
