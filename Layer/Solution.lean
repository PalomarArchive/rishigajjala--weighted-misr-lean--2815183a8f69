module

public import Layer.Budget

@[expose] public section

/-! Correctness of the bottom-up table, and the bound on solver queries. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


theorem entries_ok (a : A.OK) (sol : A.Solves θ f) (lo : 0 ≤ 1-θ) (hi : 1-θ ≤ 1)
    (k : ℕ) (m : s ∈ A.states) (n : A.level s < k) : Row A θ s (A.entries f k s) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [Instance.entries]
    by_cases eq : A.level s = k
    · simp only [ite_eq_left (And.intro m eq)]
      apply row_step a sol lo hi m
      intro c hc v
      exact ih hc (v.trans_eq eq)
    · simp only [ite_eq_right (show ¬(s ∈ A.states ∧ A.level s = k) from fun h => eq h.2)]
      exact ih m (by omega)

theorem entries_card (a : A.OK) (sol : A.Solves θ f) (k : ℕ) (s : State) :
    (A.entries f k s).card ≤ (capacity A.g * A.J + 1)^2 := by
  induction k with
  | zero => simp [Instance.entries]
  | succ k ih =>
    rw [Instance.entries]
    dsimp only
    split_ifs
    · exact update_card a sol _ _
    · exact ih

theorem outer_admissible (a : A.OK) (sub : I ⊆ A.input) (hp : Packed A.plane I) :
    A.admissible outer I := by
  refine ⟨?_,hp⟩
  intro i hi
  refine mem_filter.mpr ⟨sub hi,a.eligible _ (sub hi),fun _ _ => Set.mem_univ _,?_,?_⟩
  · exact fun _ m => (notMem_empty _ m).elim
  · rintro _ _ ⟨_,p,_,v,_⟩
    exact (v (Set.mem_univ _)).elim

theorem outer_row (a : A.OK) (sol : A.Solves θ f) (lo : 0 ≤ 1-θ) (hi : 1-θ ≤ 1) :
    Row A θ outer (A.entries f (A.states.card + 1) outer) :=
  entries_ok a sol lo hi _ (outer_mem A) (Nat.lt_succ_of_le (card_filter_le _ _))

theorem run (a : Input D U w g J) (p : 0 < θ) (q : θ < 1/2) (s : ShortLists D U w θ f) :
    Output D U w t i θ (compute D U w g J t f) := by
  let A : Instance := ⟨D,U,w,g,J,t⟩
  have r := outer_row (A := A) a s (by linarith) (by linarith)
  constructor
  · intro Y hy
    have h := r.legal Y hy
    exact ⟨h.1.trans (allowed_sub ..),h.2⟩
  · intro I sub hp m rank hr
    exact r.works _ (outer_admissible a sub hp) i m rank hr

theorem output_card (a : Input D U w g J) (s : ShortLists D U w θ f) (t : ℕ) :
    (compute D U w g J t f).card ≤ (capacity g * J + 1)^2 :=
  entries_card (A := ⟨D,U,w,g,J,t⟩) a s _ outer

/-- Agreement on small solver inputs suffices even for arbitrary solvers. -/
theorem queries {f' : Solver}
    (h : ∀ S ⊆ U, S.card ≤ listBound g J t → f S = f' S) :
    compute D U w g J t f = compute D U w g J t f' := by
  let A : Instance := ⟨D,U,w,g,J,t⟩
  have offer : A.offer f = A.offer f' := by
    funext prev s X
    unfold Instance.offer
    dsimp only
    split_ifs with ok
    · rw [h _ ok.1 ok.2]
    · rfl
  have update : A.update f = A.update f' := by
    funext prev s
    unfold Instance.update
    rw [offer]
  have eq (n : ℕ) : A.entries f n = A.entries f' n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Instance.entries,Instance.entries,ih,update]
  exact congrFun (eq _) outer

def clip (U : IDs) (g J t : ℕ) (f : Solver) : Solver :=
  fun S => if S ⊆ U ∧ S.card ≤ listBound g J t then f S else ∅

theorem compute_eq_clip (D : Plane) (U : IDs) (w : Profits) (g J t : ℕ) (f : Solver) :
    compute D U w g J t f = compute D U w g J t (clip U g J t f) :=
  queries fun _ h k => (ite_eq_left ⟨h,k⟩).symm

end Layer
