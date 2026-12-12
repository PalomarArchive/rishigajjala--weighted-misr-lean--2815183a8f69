module

public import Inner.Solution

@[expose] public section

/-!
# Access to the previous stage

A general menu is an arbitrary function of the old table. The actual
small-box method consults only the prices of boxes on the global grid,
even if the solver inspects entries outside its candidate list.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

def OnBoxes (A : Board) (x y : Stage) := ∀ P, A.grid P → x P = y P

def GridLocal (f : Menu) : Prop :=
  ∀ (A : Board) (B : Trial) (j : ℕ) (Q : Box) (x y : Stage),
    OnBoxes A x y → f A B j Q x = f A B j Q y

namespace Inner.Task

lemma decoded (t : Task) (n : ℕ) :
    (∃ i, t.decode n = .inl i) ∨ (∃ P, t.A.grid P ∧ t.decode n = .inr P) := by
  cases h : t.names[n]? with
  | none => exact .inl ⟨0,by rw [decode,h]; rfl⟩
  | some e =>
    have m : e ∈ t.names := List.mem_of_getElem? h
    rcases mem_union.mp (mem_toList.mp m) with a|b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact .inl ⟨i,by rw [decode,h]; rfl⟩
    · obtain ⟨P,g,rfl⟩ := mem_image.mp b
      exact .inr ⟨P,is_box.mp g,by rw [decode,h]; rfl⟩

variable {t : Task} {y : Stage}

lemma payload_local (e : OnBoxes t.A t.old y) : t.payload = ({t with old := y} : Task).payload := by
  funext n
  let u : Task := {t with old := y}
  change t.payload n = u.payload n
  rcases decoded t n with ⟨i,h⟩|⟨P,g,h⟩
  · have k : u.decode n = .inl i := h
    rw [payload,payload,h,k]
  · have k : u.decode n = .inr P := h
    rw [payload,payload,h,k]
    exact e P g

lemma menu_local (f : LocalMethod) (e : OnBoxes t.A t.old y) :
    t.menu f = ({t with old := y} : Task).menu f := by
  let u : Task := {t with old := y}
  have pay : t.payload = u.payload := payload_local e
  have amounts : t.amount = u.amount := by
    funext n
    rw [amount,amount,value,value,pay]
    rfl
  have profit_eq : t.profit = u.profit := by
    funext q n
    cases q <;> rw [profit,profit,amounts] <;> rfl
  have prob : t.problem = u.problem := by
    rw [problem,problem,profit_eq]
    rfl
  have ans : t.expand = u.expand := by
    funext I
    rw [expand,expand,pay]
  change t.menu f = u.menu f
  rw [menu,menu,localList,localList,prob,ans]
  rfl

end Inner.Task

theorem inner_local (l : LocalMethod) : GridLocal (innerMenu l) := by
  intro A B j Q x y e
  let t : Inner.Task := ⟨A,B,j,Q,x,coarseGrid A B j Q⟩
  exact Inner.Task.menu_local (t := t) l e

end GridMW
