module

public import Markers.Guarantee
public import Decay.Solution

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Points

/-! A grid construction that does not call a linear programming solver.
Each visit to a clique places the same amount of weight at its point.
The integer priority of a rectangle halves every d visits, where d
is its weight rounded up in units of the maximum divided by n. -/

structure Instance where
  s : IDSet
  R : MWISR.Rectangles
  w : MWISR.Values

abbrev Instance.n (A : Instance) := A.s.card
abbrev Instance.V (A : Instance) := rows A.s A.R

def Instance.W (A : Instance) :=
  if h : A.s.Nonempty then A.s.sup' h A.w else 1

def Instance.need (A : Instance) (i : ℕ) :=
  ⌈(A.n:ℝ)*A.w i/A.W⌉₊

def Instance.seen (A : Instance) (L : List Atom) (i : ℕ) : ℕ :=
  ∑ u ∈ A.V with i ∈ u, L.count u

def Instance.reward (A : Instance) (L : List Atom) (i : ℕ) :=
  priority A.n (A.need i) (A.seen L i)

def Instance.energy (A : Instance) (L : List Atom) :=
  ∑ i ∈ A.s, reserve A.n (A.need i) (A.seen L i)

def Instance.score (A : Instance) (L : List Atom) (u : Atom) :=
  ∑ i ∈ u, A.reward L i

def Instance.pick (A : Instance) (L : List Atom) :=
  if h : A.V.Nonempty then (exists_max_image A.V (A.score L) h).choose else ∅

def Instance.best (A : Instance) (L : List Atom) := A.score L (A.pick L)

/-- One visit per round until every count is large enough. -/
def Instance.visit (A : Instance) : ℕ → List Atom
  | 0 => []
  | k+1 =>
    let L := A.visit k
    if A.energy L = 0 then L else A.pick L :: L

def Instance.run (A : Instance) := A.visit (12*A.n^3)

def Instance.price (A : Instance) (u : Atom) :=
  ((A.run.count u):ℝ) * A.W / (A.n:ℝ)^2

structure Ready (A : Instance) : Prop where
  ne : A.s.Nonempty
  pos : ∀ i ∈ A.s, 0 < A.w i

variable {A : Instance} {u : Atom} {L : List Atom} {i j k n : ℕ} {x : MWISR.Values}

theorem Ready.size (a : Ready A) : 0 < A.n := card_pos.mpr a.ne
theorem Ready.sizeR (a : Ready A) : (0:ℝ) < A.n := Nat.cast_pos.mpr a.size

lemma Ready.below (a : Ready A) (m : i ∈ A.s) : A.w i ≤ A.W := by
  rw [Instance.W,dite_eq_left a.ne]
  exact le_sup' _ m

lemma Ready.top (a : Ready A) : 0 < A.W := by
  obtain ⟨i,hi⟩ := a.ne
  exact (a.pos _ hi).trans_le (a.below hi)

lemma Ready.need_pos (a : Ready A) (m : i ∈ A.s) : 0 < A.need i :=
  Nat.ceil_pos.mpr (div_pos (mul_pos a.sizeR (a.pos _ m)) a.top)

lemma Ready.need_iff (a : Ready A) : A.need i ≤ k ↔ (A.n:ℝ)*A.w i ≤ (k:ℝ)*A.W := by
  rw [Instance.need,Nat.ceil_le,div_le_iff₀ a.top]

lemma Ready.need_le (a : Ready A) (m : i ∈ A.s) : A.need i ≤ A.n :=
  a.need_iff.mpr (mul_le_mul_of_nonneg_left (a.below m) a.sizeR.le)

lemma Ready.need_cost (a : Ready A) (m : i ∈ A.s) :
    (A.need i:ℝ)*A.W ≤ (A.n:ℝ)*A.w i + A.W := by
  have x := Nat.ceil_lt_add_one (div_pos (mul_pos a.sizeR (a.pos i m)) a.top).le
  have t := mul_le_mul_of_nonneg_right x.le a.top.le
  rwa [add_mul,div_mul_cancel₀ _ a.top.ne',one_mul] at t

lemma Ready.some (a : Ready A) : A.V.Nonempty := (a.ne.product a.ne).image _

lemma Ready.chosen (a : Ready A) (L : List Atom) : A.pick L ∈ A.V := by
  rw [Instance.pick,dite_eq_left a.some]
  exact (exists_max_image A.V (A.score L) a.some).choose_spec.1

lemma Ready.maximal (a : Ready A) (L : List Atom) (m : u ∈ A.V) : A.score L u ≤ A.best L := by
  rw [Instance.best,Instance.pick,dite_eq_left a.some]
  exact (exists_max_image A.V (A.score L) a.some).choose_spec.2 u m

lemma Ready.alone (a : Ready A) (L : List Atom) (m : i ∈ A.s) : A.reward L i ≤ A.best L := by
  let v := cliqueAt A.s A.R (pointOf A.R (i,i))
  have e : v ∈ A.V := mem_image.mpr ⟨(i,i),mem_product.mpr ⟨m,m⟩,rfl⟩
  have mi : i ∈ v := mem_filter.mpr ⟨m,MWISR.PackingLP.corner _⟩
  exact (single_le_sum (f := A.reward L) (fun _ _ => Nat.zero_le _) mi).trans (a.maximal L e)

lemma push_hits (m : u ∈ A.V) (L : List Atom) (i : ℕ) :
    A.seen (u::L) i = A.seen L i + if i ∈ u then 1 else 0 := by
  simp only [Instance.seen, List.count_cons,beq_iff_eq,sum_add_distrib,
    sum_ite_eq,mem_filter,m,true_and]

end Points

end GridMW
