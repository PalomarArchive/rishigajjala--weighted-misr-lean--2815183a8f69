module

public import Net.Traversal

@[expose] public section

/-!
# Root paths through connected clusters

Use distance in the graph of clusters as the first coordinate of depth.
Within a cluster the second coordinate decreases toward a gate, which has
a neighbor one cluster level nearer the root. Root paths therefore visit
at most one cluster on any given level.
-/
open Classical Finset Function
noncomputable section
namespace Net

variable {α β : Type*} {V : Finset α} {E : α → α → Prop} {c : α → β} {x y z : α}

structure Lift (V : Finset α) (E : α → α → Prop) (c : α → β) where
  tree : Tree V E Key
  level : β → ℕ
  edge : ∀ v ∈ V, ∀ u ∈ V, E v u → level (c u) ≤ level (c v) + 1
  down : ∀ v ∈ V, c (tree.dad v) = c v ∨ level (c (tree.dad v)) < level (c v)

namespace Lift

theorem exists_tree (c : α → β) (hr : x ∈ V) (cn : ConnOn (· ∈ V) E)
    (symm : ∀ ⦃u v⦄, E u v → E v u)
    (fibers : ∀ b, ConnOn (fun v => v ∈ V ∧ c v = b) E) :
    ∃ T : Lift V E c, T.tree.root = x := by
  let U (b : β) := ∃ v ∈ V, c v = b
  let A (b d : β) := ∃ v ∈ V, ∃ u ∈ V, c v = b ∧ c u = d ∧ E v u
  have atv : ∀ v ∈ V, U (c v) := fun v hv => ⟨v,hv,rfl⟩
  have ca : ConnOn U A := by
    rintro f hf _ ⟨v,hv,rfl⟩ _ ⟨u,hu,rfl⟩
    refine cn (fun z => f (c z)) ?_ v hv u hu
    exact fun i hi j hj e => hf _ (atv i hi) _ (atv j hj) ⟨i,hi,j,hj,rfl,rfl,e⟩
  have sa : ∀ ⦃i j⦄, A i j → A j i := by
    rintro _ _ ⟨v,hv,u,hu,rfl,rfl,e⟩
    exact ⟨u,hu,v,hv,rfl,rfl,symm e⟩
  obtain ⟨d,hd⟩ := ca.distance sa (atv x hr)
  have gates : ∀ b, ∃ v, U b → (v ∈ V ∧ c v = b) ∧
      (v = x ∨ ∃ u ∈ V, E v u ∧ d (c u) < d (c v)) := by
    intro b
    by_cases hb : U b
    · by_cases he : b = c x
      · exact ⟨x,fun _ => ⟨⟨hr,he.symm⟩,Or.inl rfl⟩⟩
      obtain ⟨_,_,⟨v,hv,u,hu,hvb,rfl,e⟩,hl⟩ := hd.back b hb he
      exact ⟨v,fun _ => ⟨⟨hv,hvb⟩,Or.inr ⟨u,hu,e,hvb.symm ▸ hl⟩⟩⟩
    exact ⟨x,fun h => (hb h).elim⟩
  obtain ⟨gate,hgate⟩ := Classical.skolem.mp gates
  have layers : ∀ b, ∃ f, U b →
      Dist (fun v => v ∈ V ∧ c v = b) E (gate b) f := by
    intro b
    by_cases hb : U b
    · obtain ⟨f,hf⟩ := (fibers b).distance symm (hgate b hb).1
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ => 0,fun h => (hb h).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp layers
  let key (v : α) : Key := toLex (d (c v),f (c v) v)
  let good (v u : α) := c u = c v ∨ d (c u) < d (c v)
  have desc : ∀ v ∈ V, v ≠ x → ∃ u ∈ V, E v u ∧ key u < key v ∧ good v u := by
    intro v hv hne
    by_cases hvg : v = gate (c v)
    · have hh := (hgate (c v) (atv v hv)).2
      rw [← hvg] at hh
      obtain ⟨u,hu,e,hl⟩ := hh.resolve_left hne
      exact ⟨u,hu,e,Prod.Lex.lt_iff.mpr (Or.inl hl),Or.inr hl⟩
    obtain ⟨u,⟨hu,he⟩,e,hl⟩ :=
      (hf (c v) (atv v hv)).back v ⟨hv,rfl⟩ hvg
    refine ⟨u,hu,e,Prod.Lex.lt_iff.mpr (Or.inr ?_),Or.inl he⟩
    change d (c u) = d (c v) ∧ f (c u) u < f (c v) v
    rwa [he,eq_self_iff_true,true_and]
  obtain ⟨T,ht,_,tgood⟩ := Tree.build hr key good desc
  refine ⟨⟨T,d,?_,?_⟩,ht⟩
  · intro v hv u hu e
    exact hd.step _ (atv v hv) _ (atv u hu) ⟨v,hv,u,hu,rfl,rfl,e⟩
  intro v hv
  by_cases he : v = x
  · have e : v = T.root := he.trans ht.symm
    exact Or.inl (by rw [e,T.fixed])
  exact tgood v hv he

variable (T : Lift V E c)

theorem upstream (h : T.tree.Above x y) (hy : y ∈ V) :
    c x = c y ∨ T.level (c x) < T.level (c y) := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have hm := T.tree.above_mem (x := T.tree.dad^[n] y) ⟨n,rfl⟩ hy
    rw [iterate_succ_apply']
    rcases T.down _ hm with he | hl
    · rw [he]
      exact ih
    right
    rcases ih with he | hl'
    · rwa [he] at hl
    exact hl.trans hl'

theorem same (hx : T.tree.Above x z) (hy : T.tree.Above y z) (hz : z ∈ V)
    (eq : T.level (c x) = T.level (c y)) : c x = c y := by
  rcases T.tree.chain hx hy with h | h
  · exact (T.upstream h (T.tree.above_mem hy hz)).resolve_right (not_lt_of_ge eq.ge)
  exact ((T.upstream h (T.tree.above_mem hx hz)).resolve_right (not_lt_of_ge eq.le)).symm

theorem border (h : T.tree.Above x y) (hy : y ∈ V) (hr : c y = c T.tree.root) :
    c x = c T.tree.root := by
  have hu := T.upstream h hy
  rw [hr] at hu
  rcases hu with he | hlt
  · exact he
  have hx := T.tree.above_mem h hy
  rcases T.upstream (T.tree.rootAbove hx) hx with he | hlt'
  · exact he.symm
  exact (hlt.asymm hlt').elim

end Lift
end Net
