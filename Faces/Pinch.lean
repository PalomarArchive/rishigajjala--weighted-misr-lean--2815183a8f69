module

public import Faces.Reach

@[expose] public section
/-! Incidence of diagonal cells and occupied corners at a pinch. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {v w : Cell}

/-- A cell has the indicated grid vertex. -/
def Incident (p v : Cell) : Prop :=
  ∀ a, axis p a ≤ axis v a ∧ axis v a ≤ axis p a + 1

def Vertex (D : Plane) (i : ℕ) (v : Cell) : Prop :=
  ∀ a, left D i a ≤ axis v a ∧ axis v a ≤ right D i a

def Corner (D : Plane) (i : ℕ) (v : Cell) : Prop :=
  ∀ a, axis v a = left D i a ∨ axis v a = right D i a

theorem Incident.refl (p : Cell) : Incident p p := by intro a; omega

theorem Incident.near (hp : Incident p v) (hq : Incident q v) : Near p q := by
  apply near_of_axes
  intro a
  have := hp a
  have := hq a
  omega

theorem Incident.vertex (hp : Incident p v) (h : InBlock D i p) : Vertex D i v := by
  intro a
  have := hp a
  have := h a
  omega

theorem Vertex.contact (hi : Vertex D i v) (hj : Vertex D j v) : Contact D i j :=
  fun a => ⟨(hi a).1.trans (hj a).2,(hj a).1.trans (hi a).2⟩

theorem Vertex.cell (hv : Vertex D i v) (hi : Eligible D i) :
    ∃ p, InBlock D i p ∧ Incident p v := by
  let f a := min (axis v a) (right D i a - 1)
  let p : Cell := (f false,f true)
  have eq (a : Bool) : axis p a = f a := by cases a <;> rfl
  refine ⟨p,fun a => ?_, fun a => ?_⟩
  all_goals
    rw [eq]
    dsimp only [f]
    have := hv a
    have := size_pos hi a
    omega

theorem Vertex.touch (hv : Vertex D i v) (hi : Eligible D i) (hp : Incident p v) :
    TouchCell D i p := by
  obtain ⟨q,hq,hs⟩ := hv.cell hi
  exact ⟨q,hq,hs.near hp⟩

theorem Corner.vertex (hv : Corner D i v) (hi : Eligible D i) : Vertex D i v := by
  intro a
  have := size_pos hi a
  have := hv a
  omega

theorem Near.incident (h : Near p q) : ∃ v, Incident p v ∧ Incident q v := by
  let v : Cell := (max p.1 q.1,max p.2 q.2)
  have eq (a : Bool) : axis v a = max (axis p a) (axis q a) := by cases a <;> rfl
  refine ⟨v,fun a => ?_,fun a => ?_⟩
  all_goals rw [eq]; have := h.ax a; omega

theorem common_vertex (h : Contact D i j) (hi : Eligible D i) (hj : Eligible D j) :
    ∃ v, Vertex D i v ∧ Vertex D j v := by
  obtain ⟨p,hp,q,hq,hn⟩ := touch_of_contact hi hj h
  obtain ⟨v,h1,h2⟩ := hn.incident
  exact ⟨v,h2.vertex hp,h1.vertex hq⟩

theorem between_step (hn : Near p q) : Step p (p.1,q.2) ∧ Step (p.1,q.2) q := by
  refine ⟨⟨?_,Or.inl rfl⟩,⟨?_,Or.inr rfl⟩⟩
  all_goals unfold Near at *; dsimp only; omega

theorem near_incident_swap (hp : Incident p v) (hq : Incident q v) :
    Incident (p.1,q.2) v := cases_axis false _ (hp false) (hq true)

theorem corner_of_swap (hp : Incident p v) (hq : Incident q v)
    (hi : InBlock D i (p.1,q.2)) (h1 : ¬ InBlock D i p) (h2 : ¬ InBlock D i q) :
    Corner D i v := by
  rw [block_iff] at hi h1 h2
  simp only at hi
  intro a
  have := hp a
  have := hq a
  cases a <;> simp only [axis_false,axis_true] at * <;> omega

/-- Two different free components meeting at a vertex have two distinct
occupied corner blocks at the same vertex. -/
theorem pinch (hp : Free D I p) (hq : Free D I q) (hn : Near p q)
    (hd : ¬ Reach D I p q) :
    ∃ v, Incident p v ∧ Incident q v ∧
      ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ Corner D i v ∧ Corner D j v := by
  obtain ⟨v,hv,hw⟩ := hn.incident
  have b1 := between_step hn
  have b2 := between_step hn.symm
  have x : ¬ Free D I (p.1,q.2) :=
    fun f => hd ((step_reach hp f b1.1).trans (step_reach f hq b1.2))
  have y : ¬ Free D I (q.1,p.2) :=
    fun f => hd ((step_reach hq f b2.1).trans (step_reach f hp b2.2)).symm
  obtain ⟨i,hi,vi⟩ := occupied x
  obtain ⟨j,hj,vj⟩ := occupied y
  refine ⟨v,hv,hw,i,hi,j,hj,?_,corner_of_swap hv hw vi (hp i hi) (hq i hi),
    corner_of_swap hw hv vj (hq j hj) (hp j hj)⟩
  rintro rfl
  exact hp _ hi (cases_axis false _ (vi false) (vj true))

theorem pinch_two (hel : ∀ i ∈ I, Eligible D i)
    (hp : Free D I p) (hq : Free D I q) (hn : Near p q) (hd : ¬ Reach D I p q) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ TouchCell D i p ∧ TouchCell D j p ∧
        TouchCell D i q ∧ TouchCell D j q := by
  obtain ⟨v,hv,hw,i,hi,j,hj,ne,vi,vj⟩ := pinch hp hq hn hd
  have ai {x} (h : Incident x v) := (vi.vertex (hel _ hi)).touch (hel _ hi) h
  have aj {x} (h : Incident x v) := (vj.vertex (hel _ hj)).touch (hel _ hj) h
  exact ⟨i,hi,j,hj,ne,ai hv,aj hv,ai hw,aj hw⟩

theorem Cavity.pinch (hE : Cavity D I E) (hp : p ∈ E)
    (hq : Free D I q) (hn : Near p q) (h0 : q ∉ E) :
    ∃ i ∈ I, ∃ v, Corner D i v ∧ Incident p v := by
  obtain ⟨v,hv,_,i,hi,_,_,_,vi,_⟩ :=
    Faces.pinch (hE.free hp) hq hn fun h => h0 ((hE.mem_iff hp q).2 h)
  exact ⟨i,hi,v,vi,hv⟩

end Faces
