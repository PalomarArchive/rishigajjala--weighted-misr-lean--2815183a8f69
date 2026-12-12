module

public import Net.Drawing
public import Net.Dual

@[expose] public section

/-!
# Rectangle occurrences in the face tree

Replace each lattice point of a bag by the rectangles containing it. A
rectangle has connected occurrences because its lattice points are connected
and consecutive points share an incident square.
-/
open Classical Finset
noncomputable section
namespace Net.Grid.Layout

variable {n : ℕ} {S : Finset ℕ} (A : Layout n S)
  {i h : ℕ} {p q f : Point} {U : Finset Edge}

def occurs (T : Primal n) (i : ℕ) := (faces n).filter fun f =>
  ∃ p, A.Body i p ∧ Hosted T p f

theorem occurs_sub (T : Primal n) (i : ℕ) : A.occurs T i ⊆ faces n := filter_subset _ _

theorem mem_occurs {T : Primal n} :
    f ∈ A.occurs T i ↔ ∃ p, A.Body i p ∧ Hosted T p f := by
  exact ⟨fun h => (mem_filter.mp h).2,fun ⟨p,hp,hs⟩ =>
    mem_filter.mpr ⟨hs.valid,p,hp,hs⟩⟩

theorem occurs_live (T : Primal n) (hi : i ∈ S) : (A.occurs T i).Nonempty := by
  obtain ⟨p,hp⟩ := A.body_exists hi
  exact ⟨cell n p.1 p.2,A.mem_occurs.mpr ⟨p,hp,Hosted.of_inc (A.body_in hi hp).1
    (Incident.home n p)⟩⟩

theorem occurs_share (T : Primal n) (hi : i ∈ S) (hh : h ∈ S)
    (e : Touch A.L A.R i h) : ∃ v ∈ A.occurs T i, v ∈ A.occurs T h := by
  obtain ⟨p,hp,hp'⟩ := A.overlap hi hh e
  have hv : Hosted T p (cell n p.1 p.2) :=
    Hosted.of_inc (A.body_in hi hp).1 (Incident.home n p)
  exact ⟨_,A.mem_occurs.mpr ⟨p,hp,hv⟩,A.mem_occurs.mpr ⟨p,hp',hv⟩⟩

theorem occurs_connected {T : Primal n}
    (host : ∀ p ∈ verts n, ConnOn (Hosted T p) (Dual n U)) (hi : i ∈ S) :
    ConnOn (· ∈ A.occurs T i) (Dual n U) := by
  intro c hc f hf g hg
  let color (p : Point) := c (cell n p.1 p.2)
  have same : ∀ p, A.Body i p → ∀ v, Hosted T p v → (color p ↔ c v) := by
    intro p hp v hv
    have vp := (A.body_in hi hp).1
    have sub : ∀ w, Hosted T p w → w ∈ A.occurs T i :=
      fun _ hw => A.mem_occurs.mpr ⟨p,hp,hw⟩
    exact host _ vp c (fun a ha b hb => hc a (sub a ha) b (sub b hb))
      _ (Hosted.of_inc vp (Incident.home n p)) v hv
  have step : ∀ p, A.Body i p → ∀ q, A.Body i q → Step p q → (color p ↔ color q) := by
    intro p hp q hq e
    have vp := (A.body_in hi hp).1
    have vq := (A.body_in hi hq).1
    obtain ⟨v,hv,hv'⟩ := common_vertex_face vp vq e
    exact (same _ hp v (Hosted.of_inc vp hv)).trans (same _ hq v (Hosted.of_inc vq hv')).symm
  obtain ⟨p,hp,hpf⟩ := A.mem_occurs.mp hf
  obtain ⟨q,hq,hqg⟩ := A.mem_occurs.mp hg
  exact (same _ hp f hpf).symm.trans
    ((A.body_connected i color step p hp q hq).trans (same _ hq g hqg))

theorem no_outside (T : A.Paths) (hr : T.tree.root = (0,0)) (hi : i ∈ S) :
    outside ∉ A.occurs T.tree i := by
  intro mem
  obtain ⟨p,hp,v,hv,ha,inc⟩ := A.mem_occurs.mp mem
  have hv' : A.color v = none := A.color_none.mpr (inc.out hv)
  have hroot : A.color T.tree.root = none := A.color_none.mpr (by rw [hr]; exact Or.inl rfl)
  have h := T.border ha hv (hv'.trans hroot.symm)
  exact (A.body_in hi hp).2 (A.color_none.mp (h.trans hroot))

private theorem inward {l u a : ℤ} (hl : l+2 ≤ u) (ha : l ≤ a ∧ a ≤ u) :
    ∃ b : ℤ, (l+1 ≤ b ∧ b ≤ u-1) ∧ a ≤ b+1 ∧ b ≤ a+1 := by
  exact ⟨max (l+1) (min (u-1) a),by omega⟩

private theorem nearby (hi : i ∈ S) (hp : A.Body i p) :
    ∃ u ∈ verts n, ∃ v, A.Core i v ∧ (p = u ∨ Step p u) ∧ (u = v ∨ Step u v) := by
  have x := A.size i hi false
  have y := A.size i hi true
  obtain ⟨a,ha,hax,hxa⟩ := inward x.2.1 hp.1
  obtain ⟨b,hb,hby,hyb⟩ := inward y.2.1 hp.2
  have huu : A.Body i (a,p.2) := ⟨by dsimp; omega,hp.2⟩
  refine ⟨_,(A.body_in hi huu).1,(a,b),⟨ha,hb⟩,?_,?_⟩
  · simp only [Prod.ext_iff,Step,and_true]
    omega
  simp only [Prod.ext_iff,Step,and_true,true_and]
  omega

theorem point_levels (T : A.Paths) (hi : i ∈ S) (hp : A.Body i p) :
    T.level (A.color p) ≤ T.level (label i) + 2 ∧
    T.level (label i) ≤ T.level (A.color p) + 2 := by
  have step : ∀ u ∈ verts n, ∀ v ∈ verts n, u = v ∨ Step u v →
      T.level (A.color u) ≤ T.level (A.color v) + 1 ∧
      T.level (A.color v) ≤ T.level (A.color u) + 1 := by
    rintro u hu v hv (he | he)
    · rw [he]
      exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    exact ⟨T.edge v hv u hu he.symm,T.edge u hu v hv he⟩
  obtain ⟨u,hu,v,hv,hu',hv'⟩ := A.nearby hi hp
  have h1 := step p (A.body_in hi hp).1 u hu hu'
  have h2 := step u hu v (A.body_in hi (A.core_sub hv)).1 hv'
  rw [A.color_core hi hv] at h2
  omega

def layer (T : A.Paths) (i : ℕ) := T.level (label i) / 4

theorem layer_diff (T : A.Paths) (hi : i ∈ S) (hh : h ∈ S)
    (e : Touch A.L A.R i h) :
    A.layer T i ≤ A.layer T h + 1 ∧ A.layer T h ≤ A.layer T i + 1 := by
  obtain ⟨p,hp,hp'⟩ := A.overlap hi hh e
  have h1 := A.point_levels T hi hp
  have h2 := A.point_levels T hh hp'
  unfold layer
  omega

end Net.Grid.Layout
