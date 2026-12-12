module

public import Net.Edges
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Lattice points inside a square

The two coordinate directions correspond to the two Boolean axes used
for the rectangles. A step always joins distinct lattice points.
-/
open Classical Finset
noncomputable section
namespace Net.Grid

abbrev Point := ℤ × ℤ
abbrev Edge := Bool × Point

def Step (p q : Point) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ q.2 = p.2) ∨
  (p.2 + 1 = q.2 ∧ p.1 = q.1) ∨ (q.2 + 1 = p.2 ∧ q.1 = p.1)

theorem Step.symm {p q : Point} (h : Step p q) : Step q p := by unfold Step at *; tauto

theorem int_steps {a b : ℤ} (h : a ≤ b) (f : ℤ → Prop)
    (step : ∀ v, a ≤ v → v < b → (f v ↔ f (v+1))) : f a ↔ f b := by
  have run : ∀ x, a ≤ x → x ≤ b → (f a ↔ f x) := by
    intro x hx
    induction x, hx using Int.leInduction with
    | base => exact fun _ => Iff.rfl
    | succ x hx ih =>
      intro upper
      exact (ih (by omega)).trans (step x hx (by omega))
  exact run b h le_rfl

theorem row {U : Point → Prop} {f : Point → Prop}
    (h : ∀ p, U p → ∀ q, U q → Step p q → (f p ↔ f q))
    {a b y : ℤ} (le : a ≤ b) (sub : ∀ z, a ≤ z → z ≤ b → U (z,y)) :
    f (a,y) ↔ f (b,y) :=
  int_steps le (fun z => f (z,y)) fun z hz hz' =>
    h _ (sub z hz hz'.le) _ (sub (z+1) (by omega) (by omega)) (Or.inl ⟨rfl,rfl⟩)

theorem col {U : Point → Prop} {f : Point → Prop}
    (h : ∀ p, U p → ∀ q, U q → Step p q → (f p ↔ f q))
    {a b x : ℤ} (le : a ≤ b) (sub : ∀ z, a ≤ z → z ≤ b → U (x,z)) :
    f (x,a) ↔ f (x,b) :=
  int_steps le (fun z => f (x,z)) fun z hz hz' =>
    h _ (sub z hz hz'.le) _ (sub (z+1) (by omega) (by omega))
      (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))

def InBox (l b r t : ℤ) (p : Point) : Prop :=
  (l ≤ p.1 ∧ p.1 ≤ r) ∧ (b ≤ p.2 ∧ p.2 ≤ t)

theorem box_connected (l b r t : ℤ) : ConnOn (InBox l b r t) Step := by
  intro f hf
  have move : ∀ p, InBox l b r t p → (f (l,b) ↔ f p) := by
    rintro ⟨x,y⟩ ⟨⟨lx,xr⟩,by',yt⟩
    exact (row hf (y := b) lx fun _ hz hz' =>
      ⟨⟨hz,hz'.trans xr⟩,le_rfl,by'.trans yt⟩).trans
      (col hf (x := x) by' fun _ hz hz' => ⟨⟨lx,xr⟩,hz,hz'.trans yt⟩)
  exact fun x hx y hy => (move x hx).symm.trans (move y hy)

def verts (n : ℕ) := Icc (0 : ℤ) n ×ˢ Icc (0 : ℤ) n

def Rim (n : ℕ) (p : Point) : Prop :=
  p.1 = 0 ∨ p.1 = n ∨ p.2 = 0 ∨ p.2 = n

variable {n : ℕ} {p q : Point}

@[simp] theorem mem_verts :
    p ∈ verts n ↔ (0 ≤ p.1 ∧ p.1 ≤ n) ∧ (0 ≤ p.2 ∧ p.2 ≤ n) := by
  simp [verts]

theorem origin (n : ℕ) : ((0,0) : Point) ∈ verts n := by simp

theorem grid_connected (n : ℕ) : ConnOn (· ∈ verts n) Step := by
  have he : (· ∈ verts n) = InBox 0 0 n n := funext fun _ => propext mem_verts
  rw [he]
  exact box_connected _ _ _ _

theorem rim_connected (n : ℕ) : ConnOn (fun p => p ∈ verts n ∧ Rim n p) Step := by
  intro f hf
  have move : ∀ p, p ∈ verts n ∧ Rim n p → (f (0,0) ↔ f p) := by
    rintro ⟨x,y⟩ ⟨hp,hr⟩
    obtain ⟨⟨lx,xr⟩,by',yt⟩ := mem_verts.mp hp
    simp only [Rim] at hr
    by_cases hx : x = 0 ∨ x = n
    · refine (row hf (y := 0) lx ?_).trans (col hf (x := x) by' ?_)
      · exact fun _ hl hu => ⟨mem_verts.mpr ⟨⟨hl,hu.trans xr⟩,le_rfl,by'.trans yt⟩,
          Or.inr (Or.inr (Or.inl rfl))⟩
      · intro z hl hu
        exact ⟨mem_verts.mpr ⟨⟨lx,xr⟩,hl,hu.trans yt⟩,
          hx.elim Or.inl (fun e => Or.inr (Or.inl e))⟩
    have hy : y = 0 ∨ y = n := by tauto
    refine (col hf (x := 0) by' ?_).trans (row hf (y := y) lx ?_)
    · exact fun _ hl hu => ⟨mem_verts.mpr ⟨⟨le_rfl,lx.trans xr⟩,hl,hu.trans yt⟩,Or.inl rfl⟩
    exact fun _ hl hu =>
      ⟨mem_verts.mpr ⟨⟨hl,hu.trans xr⟩,by',yt⟩,Or.inr (Or.inr hy)⟩
  exact fun x hx y hy => (move x hx).symm.trans (move y hy)

def edges (n : ℕ) :=
  ({false} ×ˢ (Ico (0 : ℤ) n ×ˢ Icc (0 : ℤ) n)) ∪
  ({true} ×ˢ (Icc (0 : ℤ) n ×ˢ Ico (0 : ℤ) n))

def fst (e : Edge) := e.2
def snd (e : Edge) : Point :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)

@[simp] theorem horiz {x y : ℤ} :
    (false,x,y) ∈ edges n ↔ (0 ≤ x ∧ x < n) ∧ (0 ≤ y ∧ y ≤ n) := by
  simp [edges]

@[simp] theorem vert {x y : ℤ} :
    (true,x,y) ∈ edges n ↔ (0 ≤ x ∧ x ≤ n) ∧ (0 ≤ y ∧ y < n) := by
  simp [edges]

theorem endpoints {e : Edge} (he : e ∈ edges n) :
    fst e ∈ verts n ∧ snd e ∈ verts n := by
  rcases e with ⟨_ | _,x,y⟩ <;>
    simp only [horiz,vert,mem_verts,fst,snd,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem step_edge (hp : p ∈ verts n) (hq : q ∈ verts n) (h : Step p q) :
    Link (edges n) fst snd p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  simp only [Step,mem_verts] at hp hq h
  rcases h with h | h | h | h
  · refine ⟨(false,x,y),horiz.mpr (by omega),Or.inl ⟨rfl,?_⟩⟩
    exact Prod.ext h.1 h.2
  · refine ⟨(false,u,v),horiz.mpr (by omega),Or.inr ⟨rfl,?_⟩⟩
    exact Prod.ext h.1 h.2
  · refine ⟨(true,x,y),vert.mpr (by omega),Or.inl ⟨rfl,?_⟩⟩
    exact Prod.ext h.2 h.1
  refine ⟨(true,u,v),vert.mpr (by omega),Or.inr ⟨rfl,?_⟩⟩
  exact Prod.ext h.2 h.1

theorem count_verts (n : ℕ) : (verts n).card = (n+1)*(n+1) := by
  simp only [verts,card_product,Int.card_Icc,sub_zero]
  have h : ((n : ℤ)+1).toNat = n+1 := by omega
  rw [h]

theorem count_edges (n : ℕ) : (edges n).card = n*(n+1)+(n+1)*n := by
  unfold edges
  rw [card_union_of_disjoint]
  · simp only [card_product,card_singleton,one_mul,Int.card_Ico,
      Int.card_Icc,sub_zero,Int.toNat_natCast]
    have h : ((n : ℤ)+1).toNat = n+1 := by omega
    rw [h]
  rw [disjoint_left]
  intro e he hf
  have a : e.1 = false := mem_singleton.mp (mem_product.mp he).1
  have b : e.1 = true := mem_singleton.mp (mem_product.mp hf).1
  exact Bool.false_ne_true (a.symm.trans b)

end Net.Grid
