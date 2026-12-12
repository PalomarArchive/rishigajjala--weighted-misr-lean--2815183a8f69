module

public import Net.Lattice

@[expose] public section

/-!
# Faces incident with a grid vertex

At the perimeter we use the same outside symbol for every missing square.
Around a vertex the four consecutive pairs suffice even if one edge is
omitted. This includes side vertices and corners without a separate graph.
-/
open Classical Finset
noncomputable section
namespace Net.Grid

def squares (n : ℕ) := Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n
def outside : Point := (-1,-1)
def faces (n : ℕ) := insert outside (squares n)

def cell (n : ℕ) (x y : ℤ) : Point :=
  if (x,y) ∈ squares n then (x,y) else outside

def Incident (n : ℕ) (p f : Point) : Prop :=
  f = cell n p.1 p.2 ∨ f = cell n (p.1-1) p.2 ∨
  f = cell n (p.1-1) (p.2-1) ∨ f = cell n p.1 (p.2-1)

def upper (n : ℕ) (e : Edge) : Point := cell n e.2.1 e.2.2

def lower (n : ℕ) (e : Edge) : Point :=
  if e.1 then cell n (e.2.1-1) e.2.2 else cell n e.2.1 (e.2.2-1)

variable {n : ℕ} {p q f g : Point} {e : Edge}

@[simp] theorem mem_squares :
    p ∈ squares n ↔ (0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < n) := by
  simp [squares]

theorem count_faces (n : ℕ) : (faces n).card = n*n+1 := by
  have h : outside ∉ squares n := by simp [outside]
  rw [faces,card_insert_of_notMem h,squares]
  simp only [card_product,Int.card_Ico,sub_zero,Int.toNat_natCast]

theorem cell_mem (n : ℕ) (x y : ℤ) : cell n x y ∈ faces n := by
  unfold cell
  split
  · exact mem_insert_of_mem ‹_›
  · exact mem_insert_self _ _

theorem Incident.valid (h : Incident n p f) : f ∈ faces n := by
  rcases h with h | h | h | h <;> rw [h] <;> exact cell_mem _ _ _

theorem Incident.home (n : ℕ) (p : Point) :
    Incident n p (cell n p.1 p.2) := Or.inl rfl

theorem Incident.out (h : Incident n p outside) (hp : p ∈ verts n) : Rim n p := by
  by_contra hn
  rw [mem_verts] at hp
  unfold Rim at hn
  have inside : ∀ x y, (x = p.1 ∨ x = p.1-1) → (y = p.2 ∨ y = p.2-1) →
      outside ≠ cell n x y := by
    intro x y hx hy
    have ih : (x,y) ∈ squares n := by rw [mem_squares]; dsimp only; omega
    rw [cell,ite_eq_left ih]
    intro he
    have eq : (-1 : ℤ) = x := congrArg Prod.fst he
    omega
  rcases h with h | h | h | h
  · exact inside _ _ (Or.inl rfl) (Or.inl rfl) h
  · exact inside _ _ (Or.inr rfl) (Or.inl rfl) h
  · exact inside _ _ (Or.inr rfl) (Or.inr rfl) h
  exact inside _ _ (Or.inl rfl) (Or.inr rfl) h

theorem has_vertex (h : f ∈ faces n) : ∃ p ∈ verts n, Incident n p f := by
  rcases mem_insert.mp h with he | hs
  · refine ⟨(0,0),origin n,Or.inr (Or.inl ?_)⟩
    rw [he]
    simp [cell]
  have hq := mem_squares.mp hs
  exact ⟨f,mem_verts.mpr (by omega),Or.inl (by rw [cell,Prod.mk.eta,ite_eq_left hs])⟩

theorem around (n : ℕ) (e : Edge) :
    (Incident n (fst e) (upper n e) ∧ Incident n (fst e) (lower n e)) ∧
    (Incident n (snd e) (upper n e) ∧ Incident n (snd e) (lower n e)) := by
  rcases e with ⟨_ | _,x,y⟩ <;> simp [Incident,fst,snd,upper,lower]

theorem incident_pair (n : ℕ) (h : EndsAt (fst e) (snd e) p q) :
    (Incident n p (upper n e) ∧ Incident n p (lower n e)) ∧
    (Incident n q (upper n e) ∧ Incident n q (lower n e)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact around n e
  exact (around n e).symm

theorem common_vertex_face (hp : p ∈ verts n) (hq : q ∈ verts n) (s : Step p q) :
    ∃ f, Incident n p f ∧ Incident n q f := by
  obtain ⟨e,_,he⟩ := step_edge hp hq s
  have z := incident_pair n he
  exact ⟨upper n e,z.1.1,z.2.1⟩

private theorem four_sides {a b c d : Prop} {x y : ℤ} (parent : Point)
    (E : parent ≠ (x+1,y) → (a ↔ d))
    (W : parent ≠ (x-1,y) → (b ↔ c))
    (N : parent ≠ (x,y+1) → (a ↔ b))
    (S : parent ≠ (x,y-1) → (d ↔ c)) :
    (a ↔ b) ∧ (a ↔ c) ∧ (a ↔ d) := by
  rcases parent with ⟨u,v⟩
  by_cases he : (u,v) = (x+1,y)
  · have w := W (by intro hu; simp only [Prod.mk.injEq] at *; omega)
    have n := N (by intro hu; simp only [Prod.mk.injEq] at *; omega)
    have s := S (by intro hu; simp only [Prod.mk.injEq] at *; omega)
    exact ⟨n,n.trans w,(n.trans w).trans s.symm⟩
  have e := E he
  by_cases hw : (u,v) = (x-1,y)
  · have n := N (by intro hu; simp only [Prod.mk.injEq] at *; omega)
    have s := S (by intro hu; simp only [Prod.mk.injEq] at *; omega)
    exact ⟨n,e.trans s,e⟩
  have w := W hw
  by_cases hn : (u,v) = (x,y+1)
  · have s := S (by intro hu; simp only [Prod.mk.injEq] at *; omega)
    exact ⟨(e.trans s).trans w.symm,e.trans s,e⟩
  exact ⟨N hn,(N hn).trans w,e⟩

theorem around_except (hp : p ∈ verts n) (parent : Point) (c : Point → Prop)
    (eq : ∀ e ∈ edges n, ∀ q, EndsAt (fst e) (snd e) p q → parent ≠ q →
      (c (upper n e) ↔ c (lower n e))) :
    ∀ f, Incident n p f → (c f ↔ c (cell n p.1 p.2)) := by
  rcases p with ⟨x,y⟩
  simp only [mem_verts] at hp
  have east : parent ≠ (x+1,y) → (c (cell n x y) ↔ c (cell n x (y-1))) := by
    intro h
    by_cases hx : x < n
    · exact eq (false,x,y) (horiz.mpr (by omega)) _ (Or.inl ⟨rfl,rfl⟩) h
    have h' : ∀ z, cell n x z = outside := by simp [cell,hx]
    rw [h',h']
  have west : parent ≠ (x-1,y) → (c (cell n (x-1) y) ↔ c (cell n (x-1) (y-1))) := by
    intro h
    by_cases hx : 0 ≤ x-1
    · exact eq (false,x-1,y) (horiz.mpr (by omega)) _
        (Or.inr ⟨rfl,by simp [snd]⟩) h
    have h' : ∀ z, cell n (x-1) z = outside := by
      intro z
      exact ite_eq_right fun he => hx (mem_squares.mp he).1.1
    rw [h',h']
  have north : parent ≠ (x,y+1) → (c (cell n x y) ↔ c (cell n (x-1) y)) := by
    intro h
    by_cases hy : y < n
    · exact eq (true,x,y) (vert.mpr (by omega)) _ (Or.inl ⟨rfl,rfl⟩) h
    have h' : ∀ z, cell n z y = outside := by simp [cell,hy]
    rw [h',h']
  have south : parent ≠ (x,y-1) → (c (cell n x (y-1)) ↔ c (cell n (x-1) (y-1))) := by
    intro h
    by_cases hy : 0 ≤ y-1
    · exact eq (true,x,y-1) (vert.mpr (by omega)) _
        (Or.inr ⟨rfl,by simp [snd]⟩) h
    have h' : ∀ z, cell n z (y-1) = outside := by
      intro z
      exact ite_eq_right fun he => hy (mem_squares.mp he).2.1
    rw [h',h']
  obtain ⟨ab,ac,ad⟩ := four_sides parent east west north south
  rintro _ (rfl | rfl | rfl | rfl)
  · exact Iff.rfl
  · exact ab.symm
  · exact ac.symm
  exact ad.symm

end Net.Grid
