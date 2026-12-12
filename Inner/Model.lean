module

public import Global.Choices
public import Short.Problem

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

abbrev LocalMethod :=
  Short.Problem → PackingGrid.Plane → IDSet → ℕ → ℕ → ℝ → Finset IDSet

/-- An interface between the integer packing algorithm and a table entry.
Only the comparison packing must have mutually noncontacting protected entries. -/
def LocalTheorem (f : LocalMethod) : Prop :=
  ∀ {Z : Short.Problem} {D : PackingGrid.Plane} {U : IDSet} {rank : Span → ℕ}
    {g J : ℕ} {α : ℝ},
    Short.Valid Z D U rank → Layer.Input D U Z.w g J → 0 < α → α ≤ 1/20 →
    (∀ I ∈ f Z D U g J α, I ⊆ U ∧ PackingGrid.Packed D I) ∧
    ∀ I ⊆ U, PackingGrid.Packed D I →
    Net.Independent (PackingGrid.Contact D) (I ∩ Z.prot) →
    ∃ Y ∈ f Z D U g J α, Layer.preserves Z.w (1-α) I Y

end GridMW
