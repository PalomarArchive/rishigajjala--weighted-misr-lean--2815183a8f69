module

public import Faces.Current

@[expose] public section

/-! Edges on a marked side, and lattice paths inside a component of
touching blocks. The active coordinate of a direction is its normal. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {v w : Cell} {a : Bool} {d : Direction}

abbrev Side := ℕ × Direction

def sideLine (D : Plane) (s : Side) : ℤ :=
  if s.2.2 then left D s.1 s.2.1 else right D s.1 s.2.1

def sidePoint (D : Plane) (s : Side) (z : ℤ) : Cell := pair s.2.1 (sideLine D s) z

def outerCoord (D : Plane) (s : Side) : ℤ :=
  if s.2.2 then left D s.1 s.2.1 - 1 else right D s.1 s.2.1

def outside (D : Plane) (s : Side) (z : ℤ) : Cell := pair s.2.1 (outerCoord D s) z

def OnWall (D : Plane) (s : Side) (v : Cell) (a : Bool) : Prop :=
  a = !s.2.1 ∧ axis v s.2.1 = sideLine D s ∧
    left D s.1 (!s.2.1) ≤ axis v (!s.2.1) ∧ axis v (!s.2.1) < right D s.1 (!s.2.1)

def Land (D : Plane) (I : IDs) (s : Side) (z : ℤ) : Prop :=
  left D s.1 (!s.2.1) ≤ z ∧ z < right D s.1 (!s.2.1) ∧
    ∃ i ∈ I, InBlock D i (outside D s z)

def Visits (D : Plane) (I : IDs) (s : Side) : Prop := ∃ z, Land D I s z

def HasVertex (D : Plane) (I : IDs) (v : Cell) : Prop := ∃ i ∈ I, Vertex D i v

def Within (D : Plane) (I : IDs) (v : Cell) (a : Bool) : Prop :=
  ∃ i ∈ I, Vertex D i v ∧ Vertex D i (up v a)

variable {s t : Side} {x y z : ℤ}

theorem Land.wall (h : Land D I s z) :
    OnWall D s (sidePoint D s z) (!s.2.1) := by
  simpa only [OnWall,sidePoint,axis_pair,axis_pair_other,true_and] using
    (show True ∧ True ∧ left D s.1 (!s.2.1) ≤ z ∧ z < right D s.1 (!s.2.1)
      from ⟨trivial,trivial,h.1,h.2.1⟩)

theorem outside_cases (D : Plane) (s : Side) (z : ℤ) :
    outside D s z = sidePoint D s z ∨
    outside D s z = down (sidePoint D s z) (!(!s.2.1)) := by
  unfold outside sidePoint outerCoord sideLine
  split_ifs <;> simp [down]

theorem Land.vertex (h : Land D I s z) : HasVertex D I (sidePoint D s z) := by
  obtain ⟨i,hi,vi⟩ := h.2.2
  refine ⟨i,hi,Incident.vertex ?_ vi⟩
  rcases outside_cases D s z with h|h
  · rw [h]
    exact Incident.refl _
  · rw [h]
    apply cases_axis (!(!s.2.1))
    · rw [axis_down]
      omega
    · rw [axis_down_other]
      omega

theorem OnWall.axis (h : OnWall D s v a) : (!a) = s.2.1 := by simp [h.1]

theorem OnWall.adjacent (h : OnWall D s v a) (hel : Eligible D s.1) :
    (InBlock D s.1 v ∧ ¬InBlock D s.1 (down v (!a))) ∨
    (InBlock D s.1 (down v (!a)) ∧ ¬InBlock D s.1 v) := by
  rw [h.axis]
  have eq := h.2.1
  have span := h.2.2
  have lt := size_pos hel s.2.1
  unfold sideLine at eq
  split_ifs at eq
  · left
    refine ⟨cases_axis s.2.1 _ ⟨eq.ge,eq.trans_lt lt⟩ span,?_⟩
    intro k
    have := k s.2.1
    rw [axis_down] at this
    omega
  · right
    constructor
    · apply cases_axis s.2.1
      · rw [axis_down]
        omega
      · rw [axis_down_other]
        exact span
    · exact fun k => (k s.2.1).2.ne eq

theorem OnWall.same (h : OnWall D s v a) (k : OnWall D t v a)
    (he : Eligible D s.1) (hi : s.1 = t.1) : s = t := by
  obtain ⟨i,a1,b1⟩ := s
  obtain ⟨j,a2,b2⟩ := t
  change i = j at hi
  subst j
  have eq : a1 = a2 := h.axis.symm.trans k.axis
  subst a2
  have l : sideLine D (i,a1,b1) = sideLine D (i,a1,b2) := h.2.1.symm.trans k.2.1
  have pos : left D i a1 < right D i a1 := size_pos he a1
  cases b1 <;> cases b2 <;> simp [sideLine] at l ⊢ <;> omega

theorem Within.adjacent (h : Within D I v a) (he : ∀ i ∈ I, Eligible D i) :
    ∃ i ∈ I, InBlock D i v ∨ InBlock D i (down v (!a)) := by
  obtain ⟨i,hi,p,q⟩ := h
  have lo := (p a).1
  have hi' := (q a).2
  rw [axis_up] at hi'
  have oth := p (!a)
  have pos := size_pos (he _ hi) (!a)
  refine ⟨i,hi,?_⟩
  by_cases h' : axis v (!a) < right D i (!a)
  · exact Or.inl (cases_axis a _ ⟨lo,by omega⟩ ⟨oth.1,h'⟩)
  · right
    apply cases_axis (!a)
    · rw [axis_down]
      omega
    · rw [axis_down_other,Bool.not_not]
      omega

theorem wall_path (h : Land D I s x) (k : Land D J s y) :
    Path (OnWall D s) (sidePoint D s x) (sidePoint D s y) := by
  have eq (z : ℤ) : sidePoint D s z = pair (!s.2.1) z (sideLine D s) := by
    unfold sidePoint
    cases s.2.1 <;> rfl
  rw [eq,eq]
  apply straight_path
  intro v hv h1 h2
  rw [Bool.not_not] at hv
  exact ⟨rfl,hv,(le_min h.1 k.1).trans h1,
    h2.trans_le (max_le h.2.1.le k.2.1.le)⟩

theorem vertex_path (hi : i ∈ I) (hv : Vertex D i v) (hw : Vertex D i w) :
    Path (Within D I) v w := by
  have one {p q : Cell} (a : Bool) (hp : Vertex D i p) (hq : Vertex D i q)
      (eq : axis p (!a) = axis q (!a)) : Path (Within D I) p q := by
    have h : Path (Within D I) (pair a (axis p a) (axis p (!a)))
        (pair a (axis q a) (axis p (!a))) := by
      apply straight_path
      intro z hz lo lt
      have m := hp a
      have n := hq a
      refine ⟨i,hi,?_,?_⟩
      · apply cases_axis a
        · omega
        · rw [hz]
          exact hp _
      · apply cases_axis a
        · rw [axis_up]
          omega
        · rw [axis_up_other,hz]
          exact hp _
    rw [pair_axis,eq,pair_axis] at h
    exact h
  have mid : Vertex D i (w.1,v.2) := cases_axis false _ (hw false) (hv true)
  exact (one false hv mid rfl).trans (one true mid hw rfl)

theorem component_path (hel : ∀ i ∈ I, Eligible D i)
    (hc : Net.Connected (Contact D) I) (hv : HasVertex D I v) (hw : HasVertex D I w) :
    Path (Within D I) v w := by
  obtain ⟨i,hi,vi⟩ := hv
  obtain ⟨j,hj,wj⟩ := hw
  let can (i : ℕ) := ∀ x, Vertex D i x → Path (Within D I) v x
  have along (a) (ha : a ∈ I) (b) (hb : b ∈ I) (e : Contact D a b) (f : can a) : can b := by
    obtain ⟨x,xa,xb⟩ := common_vertex e (hel _ ha) (hel _ hb)
    exact fun y hy => (f _ xa).trans (vertex_path hb xb hy)
  have eq := hc can (fun a ha b hb e => ⟨along a ha b hb e,along b hb a ha (contact_symm e)⟩)
    i hi j hj
  exact eq.mp (fun _ hx => vertex_path hi vi hx) w wj

end Faces
