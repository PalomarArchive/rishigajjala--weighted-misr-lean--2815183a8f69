module

public import Faces.Bounds
public import Faces.Integrate

@[expose] public section
/-! No new cavity at a one-block sum. Split the gradient of a cavity
indicator, fixing the shared rectangle as a hole in the grid. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


structure Split (D : Plane) (I J : IDs) : Prop where
  one : ∀ i ∈ I, i ∈ J → ∀ j ∈ I, j ∈ J → i = j
  apart : ∀ i ∈ I, i ∉ J → ∀ j ∈ J, j ∉ I → ¬ Contact D i j

theorem Split.symm (h : Split D I J) : Split D J I :=
  ⟨fun i a b j c d => h.one i b a j d c,
    fun i a b j c d e => h.apart j c d i a b (contact_symm e)⟩

theorem Split.clear_near (h : Split D I J) (fp : Free D (I ∩ J) p)
    (fq : Free D (I ∩ J) q) (hp : ¬ Free D I p) (hn : Near p q) : Free D J q := by
  obtain ⟨i,hi,hx⟩ := occupied hp
  intro j hj hy
  exact h.apart _ hi (fun m => fp _ (mem_inter.mpr ⟨hi,m⟩) hx)
    _ hj (fun m => fq _ (mem_inter.mpr ⟨m,hj⟩) hy) (contact_of_near hx hy hn)

def flag (E : Set Cell) (p : Cell) : ℤ := if p ∈ E then 1 else 0

def partialGradient (D : Plane) (I : IDs) (E : Set Cell) (p q : Cell) : ℤ :=
  if Free D I p ∧ Free D I q then 0 else flag E q - flag E p

theorem partial_left (E : Set Cell) (fp : Free D I p) (fq : Free D I q) :
    partialGradient D I E p q = 0 := ite_eq_left ⟨fp,fq⟩

theorem partial_right (hE : Cavity D (I ∪ J) E) (fp : Free D J p) (fq : Free D J q)
    (s : Step p q) : partialGradient D I E p q = flag E q - flag E p := by
  unfold partialGradient
  split_ifs with h
  · have e : p ∈ E ↔ q ∈ E :=
      ⟨fun x => hE.step x s (free_union.mpr ⟨h.2,fq⟩),
       fun y => hE.step y s.symm (free_union.mpr ⟨h.1,fp⟩)⟩
    simp only [flag,e,sub_self]
  · rfl

theorem Split.curl (h : Split D I J) (hE : Cavity D (I ∪ J) E)
    (x y : ℤ) (a : Free D (I ∩ J) (x,y)) (b : Free D (I ∩ J) (x+1,y))
    (c : Free D (I ∩ J) (x,y+1)) (d : Free D (I ∩ J) (x+1,y+1)) :
    CurlZero (partialGradient D I E) x y := by
  let S (p : Cell) := Incident p (x+1,y+1)
  have fa : S (x,y) := by intro t; cases t <;> simp [axis]
  have fb : S (x+1,y) := by intro t; cases t <;> simp [axis]
  have fc : S (x,y+1) := by intro t; cases t <;> simp [axis]
  have fd : S (x+1,y+1) := Incident.refl _
  have clear (p : Cell) (hp : S p) : Free D (I ∩ J) p := by
    have u := hp false
    have v := hp true
    simp only [axis_false,axis_true] at u v
    have m : p.1 = x ∨ p.1 = x+1 := by omega
    have n : p.2 = y ∨ p.2 = y+1 := by omega
    rw [← (show (p.1,p.2) = p from rfl)]
    rcases m with m|m <;> rcases n with n|n <;> rw [m,n] <;> assumption
  unfold CurlZero horizontal vertical
  by_cases hf : ∀ p, S p → Free D I p
  · rw [partial_left _ (hf _ fa) (hf _ fb),partial_left _ (hf _ fb) (hf _ fd),
      partial_left _ (hf _ fa) (hf _ fc),partial_left _ (hf _ fc) (hf _ fd)]
  · push Not at hf
    obtain ⟨p,hp,n⟩ := hf
    have g (q) (hq : S q) : Free D J q :=
      h.clear_near (clear _ hp) (clear _ hq) n (Incident.near hp hq)
    rw [partial_right hE (g _ fa) (g _ fb) (step_pair false _ _),
      partial_right hE (g _ fb) (g _ fd) (step_pair true _ _),
      partial_right hE (g _ fa) (g _ fc) (step_pair true _ _),
      partial_right hE (g _ fc) (g _ fd) (step_pair false _ _)]
    omega

theorem Split.potential (h : Split D I J) (hel : ∀ i ∈ I, Eligible D i)
    (hE : Cavity D (I ∪ J) E) :
    ∃ P, Potential (partialGradient D I E) (Free D (I ∩ J)) P := by
  by_cases common : (I ∩ J).Nonempty
  · obtain ⟨i,hi⟩ := common
    have ui (j) (hj : j ∈ I ∩ J) : i = j :=
      h.one _ (mem_inter.mp hi).1 (mem_inter.mp hi).2 _
        (mem_inter.mp hj).1 (mem_inter.mp hj).2
    refine integrate_outside _ _ (left D i false) (right D i false)
      (left D i true) (right D i true) (-3) (bound D false) (-3) (bound D true)
      (by have := lower_bound D i false; omega) (upper_bound ..)
      (size_pos (hel i (mem_inter.mp hi).1) false)
      (by have := lower_bound D i true; omega) (upper_bound ..)
      ?_ (h.curl hE) ?_ ?_ ?_ ?_
    · intro x y
      have iff : Free D (I ∩ J) (x,y) ↔ ¬ InBlock D i (x,y) :=
        ⟨fun f => f _ hi,fun n j hj => by rw [← ui j hj]; exact n⟩
      rw [iff,block_iff]
      dsimp only
      omega
    · intro y
      exact partial_left _ (free_out false (Or.inl (by simp [axis]))) (free_out false (Or.inl (by simp [axis])))
    · intro y
      exact partial_left _ (free_out false (Or.inr le_rfl)) (free_out false (Or.inr le_rfl))
    · intro x
      exact partial_left _ (free_out true (Or.inl (by simp [axis]))) (free_out true (Or.inl (by simp [axis])))
    · intro x
      exact partial_left _ (free_out true (Or.inr le_rfl)) (free_out true (Or.inr le_rfl))
  · have clear (x) : Free D (I ∩ J) x := fun i hi => (common ⟨i,hi⟩).elim
    obtain ⟨P,hP⟩ := integrate _ (fun x y => h.curl hE x y (clear _) (clear _) (clear _) (clear _))
    exact ⟨P,fun x y _ _ => hP x y trivial trivial⟩

theorem Split.old (h : Split D I J) (hel : ∀ i ∈ I, Eligible D i)
    (hE : Cavity D (I ∪ J) E) (hp : p ∈ E) :
    p ∉ Exterior D I ∨ p ∉ Exterior D J := by
  obtain ⟨P,hP⟩ := h.potential hel hE
  by_contra! bad
  obtain ⟨u,v⟩ := bad
  have e : P home = P p := Reach.eq_of_constant u P
    fun x y hx hy s => hP.step (hx.mono inter_subset_left) (hy.mono inter_subset_left)
      s (partial_left _ hx hy) (partial_left _ hy hx)
  have same (x y : Cell) (hx : Free D J x) (hy : Free D J y) (ed : Edge x y) :
      P x - flag E x = P y - flag E y := by
    have eq := hP x y (hx.mono inter_subset_right) (hy.mono inter_subset_right) ed
    rw [partial_right hE hx hy ed.step] at eq
    omega
  have g : P home - flag E home = P p - flag E p := by
    apply Reach.eq_of_constant v (fun x => P x - flag E x)
    intro x y hx hy s
    rcases s.orient with rfl|ed|ed
    · rfl
    · exact same _ _ hx hy ed
    · exact (same _ _ hy hx ed).symm
  simp only [flag,ite_eq_right hE.1,ite_eq_left hp] at g
  omega

end Faces
