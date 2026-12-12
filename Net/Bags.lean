module

public import Net.Edges

@[expose] public section

/-!
# From connected bag occurrences to a layered elimination order

Order vertices by the depth of a highest bag containing them. The earlier
neighbors in the completion all occur together in that bag.
-/
open Classical Finset
noncomputable section
namespace Net

namespace Tree
variable {α : Type*} {V B : Finset α} {A : α → α → Prop} {f g v : α}
  (T : Tree V A ℕ)

private theorem constant_cone
    (adj : ∀ u ∈ V, ∀ w ∈ V, A u w → T.Parent u w)
    (sub : B ⊆ V) (conn : ConnOn (· ∈ B) A)
    (stop : v ∈ B → T.dad v ∈ B → T.dad v = v) :
    ∀ u ∈ B, ∀ w ∈ B, T.Above v u ↔ T.Above v w := by
  have up : ∀ x ∈ B, ∀ y ∈ B, T.dad x = y → (T.Above v x ↔ T.Above v y) := by
    rintro x hx _ hy rfl
    constructor
    · intro hv
      by_cases he : v = x
      · subst x
        rwa [stop hx hy]
      exact T.tail hv he
    exact fun h => T.trans h (T.father x)
  apply conn (T.Above v)
  intro x hx y hy e
  rcases adj x (sub hx) y (sub hy) e with h | h
  · exact up x hx y hy h
  exact (up y hy x hx h).symm

theorem top_ancestor (adj : ∀ u ∈ V, ∀ w ∈ V, A u w → T.Parent u w)
    (sub : B ⊆ V) (conn : ConnOn (· ∈ B) A)
    (hf : f ∈ B) (hmin : ∀ u ∈ B, T.dep f ≤ T.dep u) (hg : g ∈ B) :
    T.Above f g := by
  have stop : f ∈ B → T.dad f ∈ B → T.dad f = f := by
    intro _ hd
    by_cases he : f = T.root
    · rw [he,T.fixed]
    exact ((T.step f (sub hf) he).2.2.not_ge (hmin _ hd)).elim
  exact (T.constant_cone adj sub conn stop _ hf _ hg).mp (T.self f)

theorem contains_ancestor (adj : ∀ u ∈ V, ∀ w ∈ V, A u w → T.Parent u w)
    (sub : B ⊆ V) (conn : ConnOn (· ∈ B) A)
    (hf : f ∈ B) (hg : g ∈ B) (hvg : T.Above v g) (hd : T.dep f ≤ T.dep v) :
    v ∈ B := by
  by_contra hn
  have stop : v ∈ B → T.dad v ∈ B → T.dad v = v := fun h => (hn h).elim
  have hvf := (T.constant_cone adj sub conn stop _ hg _ hf).mp hvg
  exact (T.above_lt hvf (sub hf) (fun he => hn (he.symm ▸ hf))).not_ge hd

theorem toLayered [DecidableEq α] {S : Finset ℕ} {E : Graph} {k : ℕ} (j : ℕ → ℕ)
    (adj : ∀ u ∈ V, ∀ w ∈ V, A u w → T.Parent u w)
    (B : ℕ → Finset α) (sub : ∀ x ∈ S, B x ⊆ V)
    (live : ∀ x ∈ S, (B x).Nonempty)
    (conn : ∀ x ∈ S, ConnOn (· ∈ B x) A)
    (share : ∀ x ∈ S, ∀ y ∈ S, E x y → ∃ v ∈ B x, v ∈ B y)
    (diff : ∀ x ∈ S, ∀ y ∈ S, E x y → j x ≤ j y + 1 ∧ j y ≤ j x + 1)
    (bound : ∀ v ∈ V, ∀ n, (S.filter fun x => v ∈ B x ∧ j x = n).card ≤ k) :
    ∃ H o, Layered S E H o j k := by
  have sel : ∀ x, ∃ u, x ∈ S → u ∈ B x ∧ ∀ z ∈ B x, T.dep u ≤ T.dep z := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨u,hu,hmin⟩ := exists_min_image _ T.dep (live x hx)
      exact ⟨u,fun _ => ⟨hu,hmin⟩⟩
    exact ⟨T.root,fun h => (hx h).elim⟩
  obtain ⟨top,ht⟩ := Classical.skolem.mp sel
  let H : Graph := fun x y => ∃ u ∈ B x, u ∈ B y
  let o : OrderKey := fun x => toLex (T.dep (top x),x)
  have early : ∀ x ∈ S, ∀ y ∈ earlier S H o x, top x ∈ B y := by
    intro x hx y hy
    obtain ⟨hy',⟨u,hxu,hyu⟩,hlt⟩ := mem_earlier.mp hy
    have hdep : T.dep (top y) ≤ T.dep (top x) := by
      rcases Prod.Lex.lt_iff.mp hlt with h | h
      · exact le_of_lt h
      exact le_of_eq h.1
    have hu := T.top_ancestor adj (sub x hx) (conn x hx) (ht x hx).1 (ht x hx).2 hxu
    exact T.contains_ancestor adj (sub y hy') (conn y hy') (ht y hy').1 hyu hu hdep
  refine ⟨H,o,⟨⟨?_,?_,?_⟩,share,diff,?_⟩⟩
  · intro x y he
    exact congrArg Prod.snd (toLex.injective he)
  · rintro x y ⟨u,hxu,hyu⟩
    exact ⟨u,hyu,hxu⟩
  · intro x hx y hy z hz _
    exact ⟨top x,early x hx y hy,early x hx z hz⟩
  intro x hx n
  refine le_trans (card_le_card ?_) (bound (top x) (sub x hx (ht x hx).1) n)
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_earlier.mp hy').1,early x hx y hy',he⟩

end Tree
end Net
