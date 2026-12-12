module

public import AxisParallelGuillotineCuts.Analysis.Geometry.Guillotine
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.OrderIso

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section
open Classical

/-- Maps of boxes that carry axis-parallel cuts to axis-parallel cuts. -/
def mapBox (f h : ℝ ≃o ℝ) (q : Box) : Box :=
  ⟨f q.left, f q.right, h q.bot, h q.top, f.strictMono q.width_pos, h.strictMono q.height_pos⟩

def reflectBox (q : Box) : Box :=
  ⟨-q.right, -q.left, q.bot, q.top, neg_lt_neg q.width_pos, q.height_pos⟩

def imageFamily (f : Box → Box) (S : Family ℝ) : Family ℝ := fun r => ∃ q, S q ∧ f q = r

private theorem imageFamily_split (m : Box → Box) (L R : Family ℝ) :
    imageFamily m (fun q => L q ∨ R q) = fun q => imageFamily m L q ∨ imageFamily m R q := by
  funext q
  apply propext
  constructor
  · rintro ⟨a, h | h, eq⟩
    · exact Or.inl ⟨a,h,eq⟩
    · exact Or.inr ⟨a,h,eq⟩
  · rintro (⟨a,h,eq⟩ | ⟨a,h,eq⟩)
    · exact ⟨a,Or.inl h,eq⟩
    · exact ⟨a,Or.inr h,eq⟩

private theorem image_leaf (m : Box → Box) {S : Family ℝ}
    (one : ∀ a b, S a → S b → a = b) : Slicable (imageFamily m S) := by
  apply Slicable.leaf
  rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  exact congrArg m (one _ _ hu hv)

theorem slicable_mapBox (f h : ℝ ≃o ℝ) {S : Family ℝ} (t : Slicable S) :
    Slicable (imageFamily (mapBox f h) S) := by
  induction t with
  | leaf _ one => exact image_leaf _ one
  | vert x lo hi _ _ il ir =>
    rw [imageFamily_split]
    apply Slicable.vert (f x) _ _ il ir
    · rintro _ ⟨q,mem,rfl⟩
      exact f.monotone (lo q mem)
    · rintro _ ⟨q,mem,rfl⟩
      exact f.monotone (hi q mem)
  | horiz y lo hi _ _ il ir =>
    rw [imageFamily_split]
    apply Slicable.horiz (h y) _ _ il ir
    · rintro _ ⟨q,mem,rfl⟩
      exact h.monotone (lo q mem)
    · rintro _ ⟨q,mem,rfl⟩
      exact h.monotone (hi q mem)

theorem slicable_reflectBox {S : Family ℝ} (t : Slicable S) :
    Slicable (imageFamily reflectBox S) := by
  induction t with
  | leaf _ one => exact image_leaf _ one
  | vert x lo hi _ _ il ir =>
    rw [imageFamily_split]
    conv => arg 1; ext q; rw [or_comm]
    apply Slicable.vert (-x) _ _ ir il
    · rintro _ ⟨q,mem,rfl⟩
      exact neg_le_neg (hi q mem)
    · rintro _ ⟨q,mem,rfl⟩
      exact neg_le_neg (lo q mem)
  | horiz y lo hi _ _ il ir =>
    rw [imageFamily_split]
    apply Slicable.horiz y _ _ il ir
    · rintro _ ⟨q,mem,rfl⟩
      exact lo q mem
    · rintro _ ⟨q,mem,rfl⟩
      exact hi q mem

theorem g_image_ge (m : Box → Box) (inj : Function.Injective m)
    (pres : ∀ {S : Family ℝ}, Slicable S → Slicable (imageFamily m S)) (F : Finset Box) :
    g F ≤ g (F.image m) := by
  obtain ⟨A,sub,h,eq⟩ := exists_optimum F
  have ok := pres h
  have same : imageFamily m (fun q => q ∈ A) = fun q => q ∈ A.image m := by
    funext q
    simp only [imageFamily, Finset.mem_image]
  rw [same] at ok
  rw [←eq, ← Finset.card_image_of_injective A inj]
  exact le_g (Finset.image_mono m sub) ok

theorem g_image_equiv (e : Box ≃ Box)
    (fw : ∀ {S : Family ℝ}, Slicable S → Slicable (imageFamily e S))
    (bw : ∀ {S : Family ℝ}, Slicable S → Slicable (imageFamily e.symm S)) (F : Finset Box) :
    g (F.image e) = g F := by
  apply Nat.le_antisymm _ (g_image_ge _ e.injective fw F)
  have hh := g_image_ge _ e.symm.injective bw (F.image e)
  simpa [Finset.image_image] using hh

def orderBoxEquiv (f h : ℝ ≃o ℝ) : Box ≃ Box where
  toFun := mapBox f h
  invFun := mapBox f.symm h.symm
  left_inv := by rintro ⟨a,b,c,d,_,_⟩; simp [mapBox]
  right_inv := by rintro ⟨a,b,c,d,_,_⟩; simp [mapBox]

def reflectBoxEquiv : Box ≃ Box where
  toFun := reflectBox
  invFun := reflectBox
  left_inv := by rintro ⟨a,b,c,d,_,_⟩; simp [reflectBox]
  right_inv := by rintro ⟨a,b,c,d,_,_⟩; simp [reflectBox]

theorem g_mapBox (f h : ℝ ≃o ℝ) (F : Finset Box) : g (F.image (mapBox f h)) = g F :=
  g_image_equiv (orderBoxEquiv f h) (slicable_mapBox f h) (slicable_mapBox f.symm h.symm) F

theorem g_reflectBox (F : Finset Box) : g (F.image reflectBox) = g F :=
  g_image_equiv reflectBoxEquiv slicable_reflectBox slicable_reflectBox F

end
end AxisParallelGuillotineCuts.Guillotine
