module

public import Net.Capacity
public import Net.Delete
public import Net.Separator

@[expose] public section

/-!
# Rectangle contact graph theorems

The hypotheses are precisely the geometric ones in Net.Graph. Both
proofs use the same layered completion, constructed on the doubled grid.
-/
namespace Net

theorem Touch.symm {L R : Ends} {x y : ℕ} (h : Touch L R x y) : Touch L R y x :=
  fun a => (h a).symm

theorem rectDelete : RectDelete := by
  intro σ hs
  obtain ⟨q,hq,hcost⟩ := choose_parameter 128 σ hs
  refine ⟨height 128 q,?_⟩
  intro S P L R w good _ independent hw
  obtain ⟨H,o,j,g⟩ := Grid.rectangleOrder good
  exact g.sigma independent (fun _ _ h => h.symm) w hw hq hcost

theorem rectSep : RectSep := by
  intro S L R w good hw
  obtain ⟨H,o,j,g⟩ := Grid.rectangleOrder good
  obtain ⟨D,sub,size,bal⟩ := g.separator w hw
  exact ⟨D,sub,size.trans (Nat.mul_le_mul_right _ (by decide)),bal⟩

end Net
