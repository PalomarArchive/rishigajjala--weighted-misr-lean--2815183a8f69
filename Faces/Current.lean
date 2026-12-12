module

public import Faces.Pinch
public import Faces.Integrate

@[expose] public section

/-! Integer currents on directed unit edges of the lattice. The current
on a positive edge has an arbitrary sign. Rotating a divergence-free
current gives a field of potential differences on cells. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {v w z : Cell} {a : Bool}

def up (v : Cell) (a : Bool) : Cell := pair a (axis v a + 1) (axis v (!a))
def down (v : Cell) (a : Bool) : Cell := pair a (axis v a - 1) (axis v (!a))

@[simp] theorem axis_up (v : Cell) (a : Bool) : axis (up v a) a = axis v a + 1 := by
  simp [up]
@[simp] theorem axis_up_other (v : Cell) (a : Bool) : axis (up v a) (!a) = axis v (!a) := by
  simp [up]
@[simp] theorem axis_down (v : Cell) (a : Bool) : axis (down v a) a = axis v a - 1 := by
  simp [down]
@[simp] theorem axis_down_other (v : Cell) (a : Bool) : axis (down v a) (!a) = axis v (!a) := by
  simp [down]
@[simp] theorem down_up (v : Cell) (a : Bool) : down (up v a) a = v := by
  simp [down]

abbrev Current := Cell → Bool → ℤ

def div (f : Current) (v : Cell) :=
  f v false - f (down v false) false + (f v true - f (down v true) true)

def rot (f : Current) (p q : Cell) : ℤ :=
  if q.1 = p.1 + 1 then f q true else -f q false

def Dual (f : Current) (P : Cell → ℤ) : Prop :=
  ∀ v a, P v = P (down v (!a)) ↔ f v a = 0

theorem current_dual (f : Current) (h : ∀ v, div f v = 0) : ∃ P, Dual f P := by
  have curl (x y : ℤ) : CurlZero (rot f) x y := by
    have hh := h (x+1,y+1)
    simp [div,down,pair,axis] at hh
    simp [CurlZero,horizontal,vertical,rot]
    omega
  obtain ⟨P,hP⟩ := integrate _ curl
  refine ⟨P,?_⟩
  rintro ⟨x,y⟩ a
  cases a
  · have e := hP (x,y-1) (x,y) trivial trivial (Or.inr (by simp))
    simp [rot] at e
    change P (x,y) = P (x,y-1) ↔ _
    omega
  · have e := hP (x-1,y) (x,y) trivial trivial (Or.inl (by simp))
    simp [rot] at e
    change P (x,y) = P (x-1,y) ↔ _
    omega

theorem Dual.constant {f : Current} {P : Cell → ℤ} (h : Dual f P) (S : Cell → Prop)
    (zero : ∀ v a, S v → S (down v (!a)) → f v a = 0)
    (hp : S p) (hq : S q) (s : Step p q) : P p = P q := by
  have along (x : Cell) (a : Bool) (h1 : S x) (h2 : S (up x a)) : P x = P (up x a) := by
    have eq : down (up x a) (!(!a)) = x := by simp
    have z := zero _ (!a) h2 (eq.symm ▸ h1)
    exact ((h _ _).2 z |>.trans (congrArg P eq)).symm
  rcases s.orient with eq|(eq|eq)|(eq|eq)
  · rw [eq]
  · subst q; exact along _ false hp hq
  · subst q; exact along _ true hp hq
  · subst p; exact (along _ false hq hp).symm
  · subst p; exact (along _ true hq hp).symm

def delta (v w : Cell) : ℤ := if v = w then 1 else 0

def Segment (a : Bool) (fix lo hi : ℤ) (v : Cell) (b : Bool) : Prop :=
  b = a ∧ axis v (!a) = fix ∧ lo ≤ axis v a ∧ axis v a < hi

def lineFlow (a : Bool) (fix lo hi : ℤ) (v : Cell) (b : Bool) : ℤ :=
  if Segment a fix lo hi v b then 1 else 0

theorem lineFlow_div (a : Bool) (fix lo hi : ℤ) (h : lo ≤ hi) (v : Cell) :
    div (lineFlow a fix lo hi) v =
      delta v (pair a lo fix) - delta v (pair a hi fix) := by
  cases a <;>
    simp [div,lineFlow,delta,Segment,axis,pair,down,Prod.ext_iff] <;>
    split_ifs <;> omega

def Supported (R : Cell → Bool → Prop) (f : Current) : Prop :=
  ∀ v a, f v a ≠ 0 → R v a

def Path (R : Cell → Bool → Prop) (v w : Cell) : Prop :=
  ∃ f, Supported R f ∧ ∀ z, div f z = delta z v - delta z w

variable {R S : Cell → Bool → Prop}

theorem Path.refl (R : Cell → Bool → Prop) (v : Cell) : Path R v v :=
  ⟨fun _ _ => 0,fun _ _ h => (h rfl).elim,by simp [div]⟩

theorem Path.symm (h : Path R v w) : Path R w v := by
  obtain ⟨f,s,j⟩ := h
  refine ⟨fun x b => -f x b,fun x b n => s x b fun e => n (by simp [e]),?_⟩
  intro z
  have := j z
  simp only [div] at *
  omega

theorem Path.trans (h : Path R v w) (k : Path R w z) : Path R v z := by
  obtain ⟨f,s,j⟩ := h
  obtain ⟨g,t,l⟩ := k
  refine ⟨fun x b => f x b + g x b,?_,?_⟩
  · intro x b n
    by_cases e : f x b = 0
    · exact t _ _ fun h => n (by simp [h,e])
    · exact s _ _ e
  · intro x
    have := j x
    have := l x
    simp only [div] at *
    omega

theorem Path.mono (h : Path R v w) (hs : ∀ x a, R x a → S x a) : Path S v w := by
  obtain ⟨f,s,j⟩ := h
  exact ⟨f,fun x a n => hs _ _ (s _ _ n),j⟩

theorem line_supported (a : Bool) (fix lo hi : ℤ) :
    Supported (Segment a fix lo hi) (lineFlow a fix lo hi) :=
  fun _ _ h => by_contra fun e => h (ite_eq_right e)

theorem straight_path (a : Bool) (fix x y : ℤ) (R : Cell → Bool → Prop)
    (h : ∀ v, axis v (!a) = fix → min x y ≤ axis v a → axis v a < max x y → R v a) :
    Path R (pair a x fix) (pair a y fix) := by
  have part (lo hi : ℤ) (l : lo ≤ hi) (lx : min x y ≤ lo) (hy : hi ≤ max x y) :
      Path R (pair a lo fix) (pair a hi fix) := by
    refine ⟨lineFlow a fix lo hi,?_,lineFlow_div _ _ _ _ l⟩
    intro v b hn
    obtain ⟨rfl,hf,h1,h2⟩ := line_supported _ _ _ _ _ _ hn
    exact h v hf (lx.trans h1) (h2.trans_le hy)
  rcases le_total x y with e|e
  · exact part x y e (min_le_left _ _) (le_max_right _ _)
  · exact (part y x e (min_le_right _ _) (le_max_left _ _)).symm

end Faces
