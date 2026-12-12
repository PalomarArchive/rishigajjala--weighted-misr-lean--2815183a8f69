module

public import Faces.Reach

@[expose] public section
/-! An integer edge field with zero circulation on elementary squares
admits a potential. We also integrate outside one rectangular hole. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


def Edge (p q : Cell) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)

theorem Edge.step (h : Edge p q) : Step p q := by
  rcases h with rfl|rfl
  · exact step_pair false _ _
  · exact step_pair true _ _

theorem Step.orient (h : Step p q) : p = q ∨ Edge p q ∨ Edge q p := by
  unfold Edge
  simp only [Prod.ext_iff]
  unfold Step Near at h
  omega

abbrev Field := Cell → Cell → ℤ

def horizontal (f : Field) (x y : ℤ) := f (x,y) (x+1,y)
def vertical (f : Field) (x y : ℤ) := f (x,y) (x,y+1)
def CurlZero (f : Field) (x y : ℤ) : Prop :=
  horizontal f x y + vertical f (x+1) y = vertical f x y + horizontal f x (y+1)

def primitive (f : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => ∑ i ∈ range n, f (i : ℤ)
  | .negSucc n => -∑ i ∈ range (n+1), f (.negSucc i)

theorem primitive_succ (f : ℤ → ℤ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  cases x with
  | ofNat n =>
    have eq : Int.ofNat n + 1 = Int.ofNat (n+1) := rfl
    rw [eq,primitive,primitive,sum_range_succ]
    rfl
  | negSucc n =>
    cases n with
    | zero => simp [primitive]
    | succ n =>
      have eq : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      rw [eq,primitive,primitive,sum_range_succ _ (n+1)]
      omega

def chart (f : Field) (c : ℤ) (p : Cell) :=
  primitive (fun i => horizontal f i p.2) p.1 -
  primitive (fun i => horizontal f i p.2) c +
  primitive (vertical f c) p.2

theorem chart_x (f : Field) (c x y : ℤ) :
    chart f c (x+1,y) - chart f c (x,y) = horizontal f x y := by
  simp only [chart,primitive_succ]
  omega

theorem chart_y (f : Field) (c x y : ℤ)
    (h : ∀ z, min c x ≤ z → z < max c x → CurlZero f z y) :
    chart f c (x,y+1) - chart f c (x,y) = vertical f x y := by
  let d (z : ℤ) := chart f c (z,y+1) - chart f c (z,y) - vertical f z y
  have eq : d c = d x := by
    apply segment_eq
    intro z hz lt
    have h1 := chart_x f c z y
    have h2 := chart_x f c z (y+1)
    have h3 := h z hz lt
    unfold CurlZero at h3
    dsimp only [d]
    omega
  have d0 : d c = 0 := by
    simp only [d,chart,primitive_succ]
    omega
  dsimp only [d] at eq d0
  omega

def Potential (f : Field) (clear : Cell → Prop) (P : Cell → ℤ) : Prop :=
  ∀ p q, clear p → clear q → Edge p q → P q - P p = f p q

theorem Potential.step {f : Field} {clear : Cell → Prop} {P : Cell → ℤ}
    (hf : Potential f clear P) (hp : clear p) (hq : clear q) (s : Step p q)
    (h1 : f p q = 0) (h2 : f q p = 0) : P p = P q := by
  rcases s.orient with e|e|e
  · rw [e]
  · have := hf _ _ hp hq e
    omega
  · have := hf _ _ hq hp e
    omega

theorem integrate (f : Field) (h : ∀ x y, CurlZero f x y) :
    ∃ P, Potential f (fun _ => True) P := by
  refine ⟨chart f 0,?_⟩
  rintro ⟨x,y⟩ q _ _ (rfl|rfl)
  · exact chart_x f _ _ _
  · exact chart_y f 0 x y fun z _ _ => h z y

/-- The charts from the two sides agree where a complete horizontal
line can be moved to infinity without entering the rectangular hole. -/
theorem charts_agree (f : Field) (a b y z : ℤ)
    (h0 : ∀ x, horizontal f x z = 0) (ha : ∀ y, vertical f a y = 0)
    (hb : ∀ y, vertical f b y = 0)
    (h : ∀ x w, min y z ≤ w → w < max y z → CurlZero f x w) (x : ℤ) :
    chart f a (x,y) = chart f b (x,y) := by
  let d (w : ℤ) := chart f a (x,w) - chart f b (x,w)
  have eq : d y = d z := by
    apply segment_eq
    intro w hw lt
    have h1 := chart_y f a x w fun u _ _ => h u w hw lt
    have h2 := chart_y f b x w fun u _ _ => h u w hw lt
    dsimp only [d]
    omega
  have base (c : ℤ) (hc : ∀ y, vertical f c y = 0) :
      chart f c (x,z) = primitive (fun _ => 0) z := by
    have eq' : vertical f c = (fun _ => 0) := funext hc
    have same : primitive (fun i => horizontal f i z) x =
        primitive (fun i => horizontal f i z) c :=
      segment_eq _ fun w _ _ => by rw [primitive_succ,h0,add_zero]
    simp only [chart,same,eq',sub_self,zero_add]
  dsimp only [d] at eq
  rw [base a ha,base b hb] at eq
  omega

/-- A source-free square field away from one hole integrates globally
off that hole if the outer frame carries zero increments. -/
theorem integrate_outside (f : Field) (clear : Cell → Prop)
    (l r d u a b e g : ℤ) (hl : a < l) (hr : r ≤ b) (hw : l < r)
    (hd : e < d) (hu : u ≤ g)
    (shape : ∀ x y, clear (x,y) ↔ x < l ∨ r ≤ x ∨ y < d ∨ u ≤ y)
    (h : ∀ x y, clear (x,y) → clear (x+1,y) → clear (x,y+1) → clear (x+1,y+1) →
      CurlZero f x y)
    (ha : ∀ y, vertical f a y = 0) (hb : ∀ y, vertical f b y = 0)
    (he : ∀ x, horizontal f x e = 0) (hg : ∀ x, horizontal f x g = 0) :
    ∃ P, Potential f clear P := by
  have full (x y : ℤ) (c : x+1 < l ∨ r ≤ x ∨ y+1 < d ∨ u ≤ y ∨
      ((y < d ∨ u ≤ y) ∧ (y+1 < d ∨ u ≤ y+1))) : CurlZero f x y := by
    apply h
    all_goals rw [shape]; omega
  have agree (x y : ℤ) (out : y < d ∨ u ≤ y) : chart f a (x,y) = chart f b (x,y) := by
    rcases out with back|front
    · exact charts_agree f a b y e he ha hb
        (fun x y hy lt => full _ _ (by omega)) x
    · exact charts_agree f a b y g hg ha hb
        (fun x y hy lt => full _ _ (by omega)) x
  let P (p : Cell) := if p.1 < l then chart f a p else chart f b p
  refine ⟨P,?_⟩
  rintro ⟨x,y⟩ q hp hq (rfl|rfl)
  · simp only [shape] at hp hq
    dsimp only [P]
    by_cases m : x+1 < l
    · rw [ite_eq_left m,ite_eq_left (show x < l by omega)]
      exact chart_x _ _ _ _
    · rw [ite_eq_right m]
      by_cases n : x < l
      · rw [ite_eq_left n,agree x y (by omega)]
        exact chart_x _ _ _ _
      · rw [ite_eq_right n]
        exact chart_x _ _ _ _
  · simp only [shape] at hp hq
    dsimp only [P]
    by_cases m : x < l
    · rw [ite_eq_left m,ite_eq_left m]
      exact chart_y f a x y fun z hz lt => full z y (by omega)
    · rw [ite_eq_right m,ite_eq_right m]
      exact chart_y f b x y fun z hz lt => full z y (by omega)

end Faces
