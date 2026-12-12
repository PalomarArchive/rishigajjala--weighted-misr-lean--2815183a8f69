module

public import Net.Faces
public import Net.Clusters

@[expose] public section

/-!
# Draw a finite family of rectangles on a padded square grid

Doubling coordinates leaves an interior lattice point in every block.
For the grid tree the border is one cluster, each strict rectangle interior
is one cluster and remaining grid points are singleton clusters.
-/
open Classical Finset
noncomputable section
namespace Net.Grid

structure Layout (n : ℕ) (S : Finset ℕ) where
  L : Ends
  R : Ends
  size : ∀ i ∈ S, ∀ a, 0 < L i a ∧ L i a + 2 ≤ R i a ∧ R i a < n
  sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    R i false ≤ L j false ∨ R j false ≤ L i false ∨
    R i true ≤ L j true ∨ R j true ≤ L i true

variable {n : ℕ} {S : Finset ℕ} {i h : ℕ} {p q : Point}

theorem draw {L R : Ends} (good : Rectangles S L R) :
    ∃ (n : ℕ) (A : Layout n S), Touch L R = Touch A.L A.R := by
  let span (i : ℕ) := (L i false).natAbs + (L i true).natAbs +
    (R i false).natAbs + (R i true).natAbs
  let m := S.sup span
  let n := 4*m+2
  let shift (x : ℤ) := 2*x + (2*(m : ℤ)+1)
  let l : Ends := fun i a => shift (L i a)
  let r : Ends := fun i a => shift (R i a)
  have size : ∀ i ∈ S, ∀ a, 0 < l i a ∧ l i a + 2 ≤ r i a ∧ r i a < n := by
    intro i hi a
    have hm : span i ≤ m := le_sup hi
    have pos := good.1 i hi a
    dsimp only [span] at hm
    dsimp only [l,r,shift,n]
    cases a <;> omega
  have sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      r i false ≤ l j false ∨ r j false ≤ l i false ∨
      r i true ≤ l j true ∨ r j true ≤ l i true := by
    intro i hi j hj hne
    by_contra hn
    apply good.2 i hi j hj hne
    dsimp only [r,l,shift] at hn
    intro a
    cases a <;> omega
  refine ⟨n,⟨l,r,size,sep⟩,?_⟩
  funext i j
  apply propext
  change Touch L R i j ↔ Touch l r i j
  unfold Touch l r shift
  constructor <;> intro hc a <;> have hh := hc a <;> omega

abbrev Color := Option (ℕ ⊕ Point)
def label (i : ℕ) : Color := some (Sum.inl i)
def single (p : Point) : Color := some (Sum.inr p)

namespace Layout
variable (A : Layout n S)

def Body (i : ℕ) :=
  InBox (A.L i false) (A.L i true) (A.R i false) (A.R i true)

def Core (i : ℕ) :=
  InBox (A.L i false + 1) (A.L i true + 1) (A.R i false - 1) (A.R i true - 1)

theorem body_connected (i : ℕ) : ConnOn (A.Body i) Step := box_connected _ _ _ _

theorem body_exists (hi : i ∈ S) : ∃ p, A.Body i p := by
  have hx := A.size i hi false
  have hy := A.size i hi true
  exact ⟨(A.L i false,A.L i true),by simp only [Body,InBox]; omega⟩

theorem core_sub (hp : A.Core i p) : A.Body i p := by
  unfold Core InBox at hp
  unfold Body InBox
  omega

theorem body_in (hi : i ∈ S) (hp : A.Body i p) : p ∈ verts n ∧ ¬Rim n p := by
  have hx := A.size i hi false
  have hy := A.size i hi true
  unfold Body InBox at hp
  rw [mem_verts]
  unfold Rim
  omega

theorem core_unique (hi : i ∈ S) (hh : h ∈ S)
    (hp : A.Core i p) (hq : A.Body h p) : i = h := by
  by_contra hne
  have hs := A.sep i hi h hh hne
  unfold Core InBox at hp
  unfold Body InBox at hq
  omega

theorem overlap (hi : i ∈ S) (hh : h ∈ S) (ht : Touch A.L A.R i h) :
    ∃ p, A.Body i p ∧ A.Body h p := by
  refine ⟨(max (A.L i false) (A.L h false),max (A.L i true) (A.L h true)),?_⟩
  have h1 := A.size i hi false
  have h2 := A.size i hi true
  have h3 := A.size h hh false
  have h4 := A.size h hh true
  have ht1 := ht false
  have ht2 := ht true
  simp only [Body,InBox]
  omega

def color (p : Point) : Color :=
  if Rim n p then none
  else if h : ∃ i ∈ S, A.Core i p then label h.choose
  else single p

theorem color_none : A.color p = none ↔ Rim n p := by
  unfold color
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by split <;> simp [label,single]) ‹_›

theorem color_owner (he : A.color p = label i) : i ∈ S ∧ A.Core i p := by
  unfold color at he
  split at he
  · simp [label] at he
  split at he
  · rename_i h
    have e : h.choose = i := by simpa [label] using he
    exact e ▸ h.choose_spec
  simp [label,single] at he

theorem color_core (hi : i ∈ S) (hp : A.Core i p) : A.color p = label i := by
  have hn := (A.body_in hi (A.core_sub hp)).2
  have h : ∃ j ∈ S, A.Core j p := ⟨i,hi,hp⟩
  rw [color,ite_eq_right hn,dite_eq_left h]
  exact congrArg label (A.core_unique h.choose_spec.1 hi h.choose_spec.2 (A.core_sub hp))

theorem color_single (he : A.color p = single q) : p = q := by
  unfold color at he
  split at he
  · simp [single] at he
  split at he
  · simp [label,single] at he
  simpa only [single,Option.some.injEq,Sum.inr.injEq] using he

theorem colored_connected (d : Color) :
    ConnOn (fun p => p ∈ verts n ∧ A.color p = d) Step := by
  rcases d with _ | i
  · simp only [A.color_none]
    exact rim_connected n
  rcases i with i | v
  · change ConnOn (fun p => p ∈ verts n ∧ A.color p = label i) Step
    by_cases hi : i ∈ S
    · have eq : (fun p => p ∈ verts n ∧ A.color p = label i) = A.Core i := by
        funext p
        exact propext ⟨fun h => (A.color_owner h.2).2,fun h =>
          ⟨(A.body_in hi (A.core_sub h)).1,A.color_core hi h⟩⟩
      rw [eq]
      exact box_connected _ _ _ _
    intro _ _ p hp
    exact (hi (A.color_owner hp.2).1).elim
  intro f _ p hp q hq
  rw [A.color_single hp.2,A.color_single hq.2]

abbrev Paths := Lift (verts n) Step A.color

theorem paths : ∃ T : A.Paths, T.tree.root = (0,0) :=
  Lift.exists_tree A.color (origin n) (grid_connected n) (fun _ _ h => h.symm)
    A.colored_connected

/-- Two different rectangles meeting the same cluster must meet at one
and the same singleton lattice point. -/
theorem cluster_shared (hi : i ∈ S) (hh : h ∈ S) (hp : A.Body i p) (hq : A.Body h q)
    (he : A.color p = A.color q) : i = h ∨ p = q := by
  cases hc : A.color p with
  | none => exact ((A.body_in hi hp).2 (A.color_none.mp hc)).elim
  | some b =>
    have hd := he.symm.trans hc
    rcases b with j | v
    · have h1 := A.color_owner (i := j) hc
      have h2 := A.color_owner (i := j) hd
      exact Or.inl ((A.core_unique h1.1 hi h1.2 hp).symm.trans
        (A.core_unique h2.1 hh h2.2 hq))
    exact Or.inr ((A.color_single (q := v) hc).trans (A.color_single hd).symm)

end Layout
end Net.Grid
