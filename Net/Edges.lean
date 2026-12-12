module

public import Net.Traversal

@[expose] public section

/-!
# Counting the edges of a rooted tree

An edge has a name and two ends. Keeping the names handles coincident
dual adjacencies without any simplicity assumptions.
-/
open Classical Finset
noncomputable section
namespace Net

variable {α ε δ : Type*} {V : Finset α} {E : α → α → Prop}
  {a b : ε → α} {pool : Finset ε} {x y : α}

def EndsAt (v w x y : α) : Prop := (v = x ∧ w = y) ∨ (v = y ∧ w = x)

theorem EndsAt.symm {u v : α} (h : EndsAt u v x y) : EndsAt u v y x :=
  Or.symm h

def Link (pool : Finset ε) (a b : ε → α) (x y : α) : Prop :=
  ∃ e ∈ pool, EndsAt (a e) (b e) x y

theorem Link.symm (h : Link pool a b x y) : Link pool a b y x := by
  obtain ⟨e,he,hxy⟩ := h
  exact ⟨e,he,hxy.symm⟩

namespace Tree
variable [LinearOrder δ] (T : Tree V E δ)

def Parent (x y : α) : Prop := T.dad x = y ∨ T.dad y = x

theorem flip (h : T.Parent x y) : T.Parent y x := Or.symm h

theorem orient {v w : α} (h : T.Parent v w) (he : EndsAt v w x y) : T.Parent x y := by
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact T.flip h

theorem select [Nonempty ε]
    (cover : ∀ x ∈ V, ∀ y ∈ V, E x y → Link pool a b x y) :
    ∃ U ⊆ pool, U.card = V.card - 1 ∧ ∀ e ∈ U, T.Parent (a e) (b e) := by
  let W := V.erase T.root
  have ex : ∀ v, ∃ e, v ∈ W → e ∈ pool ∧ EndsAt (a e) (b e) v (T.dad v) := by
    intro v
    by_cases hv : v ∈ W
    · obtain ⟨hne,hvm⟩ := mem_erase.mp hv
      obtain ⟨hp,hed,_⟩ := T.step v hvm hne
      obtain ⟨e,he,h⟩ := cover v hvm _ hp hed
      exact ⟨e,fun _ => ⟨he,h⟩⟩
    exact ⟨Classical.arbitrary _,fun h => (hv h).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp ex
  have inj : Set.InjOn f (↑W : Set α) := by
    intro u hu v hv he
    have hu' := (hf _ hu).2
    rw [he] at hu'
    have hv' := (hf _ hv).2
    obtain ⟨nu,hmu⟩ := mem_erase.mp hu
    obtain ⟨nv,hmv⟩ := mem_erase.mp hv
    have du := (T.step u hmu nu).2.2
    have dv := (T.step v hmv nv).2.2
    have ne : ¬(T.dad u = v ∧ T.dad v = u) := by
      rintro ⟨h1,h2⟩
      rw [h1] at du
      rw [h2] at dv
      exact du.asymm dv
    rcases hu' with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hv' with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · exact h1.symm.trans h3
    · exact (ne ⟨h2.symm.trans h4,h3.symm.trans h1⟩).elim
    · exact (ne ⟨h1.symm.trans h3,h4.symm.trans h2⟩).elim
    · exact h2.symm.trans h4
  refine ⟨W.image f,image_subset_iff.mpr (fun v hv => (hf v hv).1),?_,?_⟩
  · rw [card_image_iff.mpr inj]
    exact card_erase_of_mem T.valid
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  rcases (hf v hv).2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl (by rw [h1,h2])
  exact Or.inr (by rw [h1,h2])

theorem all_parent [Nonempty ε]
    (cover : ∀ x ∈ V, ∀ y ∈ V, E x y → Link pool a b x y)
    (size : pool.card ≤ V.card - 1) :
    ∀ x ∈ V, ∀ y ∈ V, E x y → T.Parent x y := by
  obtain ⟨U,hu,hcard,hp⟩ := T.select cover
  have he : U = pool := eq_of_subset_of_card_le hu (hcard.symm ▸ size)
  rw [he] at hp
  intro v hv u hu' e
  obtain ⟨l,hl,hvu⟩ := cover v hv u hu' e
  exact T.orient (hp l hl) hvu

end Tree
end Net
