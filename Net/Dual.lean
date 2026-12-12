module

public import Net.Faces
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The complementary edges give a face tree

Fix any rooted grid spanning tree. The faces incident to the descendants
of a vertex are connected across non-tree edges. At the root these are all
faces. Counting the remaining edges then proves that this connected dual
is itself a tree.
-/
open Classical Finset
noncomputable section
namespace Net.Grid

variable {n : ℕ}

abbrev Primal (n : ℕ) := Tree (verts n) Step Key

def Hosted (T : Primal n) (p f : Point) : Prop :=
  ∃ v ∈ verts n, T.Above p v ∧ Incident n v f

def Dual (n : ℕ) (U : Finset Edge) : Point → Point → Prop :=
  Link (edges n \ U) (upper n) (lower n)

variable {T : Primal n} {U : Finset Edge} {p q f g : Point}

theorem Hosted.valid (h : Hosted T p f) : f ∈ faces n := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.valid

theorem Hosted.of_inc (hp : p ∈ verts n) (hf : Incident n p f) :
    Hosted T p f := ⟨p,hp,T.self p,hf⟩

theorem Hosted.up (h : Hosted T q f) (hpq : T.Above p q) : Hosted T p f := by
  obtain ⟨v,hv,ha,hi⟩ := h
  exact ⟨v,hv,T.trans hpq ha,hi⟩

theorem Hosted.root (A : Primal n) (h : f ∈ faces n) : Hosted A A.root f := by
  obtain ⟨v,hv,hi⟩ := has_vertex h
  exact ⟨v,hv,A.rootAbove hv,hi⟩

theorem Dual.symm (h : Dual n U p q) : Dual n U q p := Link.symm h

private theorem incident_color
    (tree : ∀ e ∈ U, T.Parent (fst e) (snd e))
    (hp : p ∈ verts n) (c : Point → Prop)
    (hc : ∀ x, Hosted T p x → ∀ y, Hosted T p y → Dual n U x y → (c x ↔ c y))
    (kids : ∀ v ∈ verts n, T.Above p v → p ≠ v →
      ∀ x, Hosted T v x → ∀ y, Hosted T v y → (c x ↔ c y)) :
    ∀ x, Incident n p x → (c x ↔ c (cell n p.1 p.2)) := by
  apply around_except hp (T.dad p)
  intro e he v endpts hn
  obtain ⟨⟨ap,bp⟩,av,bv⟩ := incident_pair n endpts
  by_cases used : e ∈ U
  · have hparent := T.orient (tree e used) endpts
    have vp : T.dad v = p := hparent.resolve_left hn
    have hv : v ∈ verts n := by
      rcases endpts with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (endpoints he).2
      exact (endpoints he).1
    have ha : T.Above p v := vp ▸ T.father v
    have ne : p ≠ v := by
      intro h
      subst v
      exact hn vp
    exact kids v hv ha ne _ (Hosted.of_inc hv av) _ (Hosted.of_inc hv bv)
  exact hc _ (Hosted.of_inc hp ap) _ (Hosted.of_inc hp bp)
    ⟨e,mem_sdiff.mpr ⟨he,used⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem hosted_color
    (tree : ∀ e ∈ U, T.Parent (fst e) (snd e))
    (hp : p ∈ verts n) (c : Point → Prop)
    (hc : ∀ x, Hosted T p x → ∀ y, Hosted T p y → Dual n U x y → (c x ↔ c y))
    (kids : ∀ v ∈ verts n, T.Above p v → p ≠ v →
      ∀ x, Hosted T v x → ∀ y, Hosted T v y → (c x ↔ c y)) :
    ∀ f, Hosted T p f → (c f ↔ c (cell n p.1 p.2)) := by
  rintro f ⟨v,hv,⟨m,hvp⟩,hi⟩
  induction m generalizing v f with
  | zero =>
    change v = p at hvp
    subst v
    exact incident_color tree hp c hc kids f hi
  | succ m ih =>
    have hanc : T.Above p v := ⟨m+1,hvp⟩
    by_cases he : p = v
    · subst v
      exact incident_color tree hp c hc kids f hi
    have hn : v ≠ T.root := by
      intro hroot
      have hlt := T.above_lt hanc hv he
      have hle := T.above_le (T.rootAbove hp) hp
      rw [hroot] at hlt
      exact hlt.not_ge hle
    obtain ⟨hd,st,_⟩ := T.step v hv hn
    obtain ⟨g,hvg,hdg⟩ := common_vertex_face hv hd st
    have hfg := kids v hv hanc he _ (Hosted.of_inc hv hi) _ (Hosted.of_inc hv hvg)
    rw [Function.iterate_succ_apply] at hvp
    exact hfg.trans (ih _ _ hd hdg hvp)

theorem host_connected (tree : ∀ e ∈ U, T.Parent (fst e) (snd e)) :
    ∀ p ∈ verts n, ConnOn (Hosted T p) (Dual n U) := by
  intro p hp
  by_contra hn
  let bad := (verts n).filter fun v => ¬ ConnOn (Hosted T v) (Dual n U)
  have hb : bad.Nonempty := ⟨p,mem_filter.mpr ⟨hp,hn⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image bad T.dep hb
  obtain ⟨hv',fail⟩ := mem_filter.mp hv
  apply fail
  intro c hc x hx y hy
  have kids : ∀ u ∈ verts n, T.Above v u → v ≠ u →
      ∀ a, Hosted T u a → ∀ b, Hosted T u b → (c a ↔ c b) := by
    intro u hu ha hne
    have ok : ConnOn (Hosted T u) (Dual n U) := by
      by_contra hf
      exact (T.above_lt ha hu hne).not_ge (hm _ (mem_filter.mpr ⟨hu,hf⟩))
    exact ok c fun a ha' b hb' => hc a (ha'.up ha) b (hb'.up ha)
  have same := hosted_color tree hv' c hc kids
  exact (same x hx).trans (same y hy).symm

theorem dual_connected (tree : ∀ e ∈ U, T.Parent (fst e) (snd e)) :
    ConnOn (· ∈ faces n) (Dual n U) := by
  intro c hc x hx y hy
  exact host_connected tree _ T.valid c (fun a ha b hb => hc a ha.valid b hb.valid)
    x (Hosted.root T hx) y (Hosted.root T hy)

theorem dual_count (sub : U ⊆ edges n) (hu : U.card = (verts n).card - 1) :
    (edges n \ U).card = (faces n).card - 1 := by
  rw [card_sdiff_of_subset sub,hu,count_edges,count_faces,count_verts]
  have h : n*(n+1)+(n+1)*n = (n*n+n+n)+n*n := by ring
  have v : (n+1)*(n+1) = n*n+n+n+1 := by ring
  rw [h,v,Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.add_sub_cancel]

/-- No planar embedding theorem is needed. The labels of the face tree
are its actual unit squares together with one outside symbol. -/
theorem face_tree (T : Primal n) :
    ∃ (U : Finset Edge) (A : Tree (faces n) (Dual n U) ℕ),
      (∀ x ∈ faces n, ∀ y ∈ faces n, Dual n U x y → A.Parent x y) ∧
      (∀ p ∈ verts n, ConnOn (Hosted T p) (Dual n U)) := by
  obtain ⟨U,sub,num,tree⟩ := T.select (pool := edges n) (a := fst) (b := snd)
    (fun _ hp _ hq => step_edge hp hq)
  have conn := dual_connected tree
  have ho : outside ∈ faces n := mem_insert_self _ _
  obtain ⟨A,_⟩ := Tree.breadth ho conn (fun _ _ h => h.symm)
  refine ⟨U,A,?_,host_connected tree⟩
  exact A.all_parent (a := upper n) (b := lower n) (fun _ _ _ _ h => h)
    (dual_count sub num).le

end Net.Grid
