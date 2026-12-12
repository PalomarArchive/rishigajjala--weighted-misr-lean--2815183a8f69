module

public import Solution

@[expose] public section

/-! A two-rectangle check on the modified program's cutoff. -/
namespace Article.Control
open Finset Convention Rule
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Even on positive weights and two separated squares the modified program
can discard a rectangle. This follows from its uniform weight cutoff. -/
theorem table_can_lose (ε : ℝ) (he : 0 < ε) :
    ∃ F : Family, F.ids.card = 2 ∧ Valid interior F ∧ Packing closed F F.ids ∧
      ∃ w : Weights F, (∀ i ∈ F.ids, 0 < extend w i) ∧
        ∀ c, weight w (table ε c F w) < OPT c F w := by
  obtain ⟨a,ha,_,_,h⟩ := modified_table ε he
  let L : Rectangle := ⟨0,1,0,1,by norm_num,by norm_num⟩
  let R : Rectangle := ⟨2,3,0,1,by norm_num,by norm_num⟩
  let F : Family := ⟨{0,1}, fun i _ => if i = 0 then L else R⟩
  let w : Weights F := fun i _ => if i = 0 then 1 else a/4
  have v : Valid interior F := by
    norm_num [Valid,F,Family.box,L,R]
  have p (c : Convention) : Packing c F F.ids := by
    cases c <;> norm_num [Packing,F,Family.box,L,R,Apart,policy,before]
  have val : extend w 1 = a/4 := by norm_num [extend,w,F]
  have pos : ∀ i ∈ F.ids, 0 < extend w i := by
    norm_num [F,extend,w,ha]
  have nn : Nonnegative w := by
    intro i m
    simpa only [extend,dite_eq_left m] using (pos _ m).le
  refine ⟨F,by simp [F],v,p closed,w,pos,?_⟩
  intro c
  have vc : Valid c F := fun _ => v rfl
  obtain ⟨q,_,z⟩ := h c F vc w nn
  have miss : 1 ∉ table ε c F w := by
    intro mem
    have g := (z _ mem).2 0 (by simp [F])
    rw [val,show extend w 0 = 1 by norm_num [extend,w,F],show F.ids.card = 2 by simp [F]] at g
    norm_num at g
    linarith
  have m1 : 1 ∈ F.ids := by simp [F]
  have sub : table ε c F w ⊆ F.ids.erase 1 := by
    intro i m
    exact mem_erase.mpr ⟨fun e => miss (e ▸ m),q.1 m⟩
  have weak : weight w (table ε c F w) ≤ weight w (F.ids.erase 1) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ m _ => (pos _ (mem_of_mem_erase m)).le)
  have same : weight w (F.ids.erase 1) + extend w 1 = weight w F.ids :=
    sum_erase_add _ _ m1
  exact weak.trans_lt ((lt_add_of_pos_right _ (pos _ m1)).trans_le
    (same.trans_le (le_opt (p c) w)))

end
end Article.Control
