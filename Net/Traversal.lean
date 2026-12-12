module

public import Net.Order
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# Finite rooted graphs

Distances are only used on connected domains. A rooted spanning tree is
specified by a parent function and a strictly decreasing label. No graph
library conventions about multiple edges or loops are needed.
-/
open Classical Finset Function
noncomputable section
namespace Net

variable {α β δ : Type*} {U : α → Prop} {E : α → α → Prop}
  {root x y z : α}

def ConnOn (U : α → Prop) (E : α → α → Prop) : Prop :=
  ∀ f : α → Prop, (∀ x, U x → ∀ y, U y → E x y → (f x ↔ f y)) →
    ∀ x, U x → ∀ y, U y → (f x ↔ f y)

structure Dist (U : α → Prop) (E : α → α → Prop) (root : α) (d : α → ℕ) : Prop where
  zero : d root = 0
  step : ∀ x, U x → ∀ y, U y → E x y → d y ≤ d x + 1
  back : ∀ x, U x → x ≠ root → ∃ y, U y ∧ E x y ∧ d y < d x

def withinSteps (U : α → Prop) (E : α → α → Prop) (root : α) : ℕ → α → Prop
  | 0, x => x = root
  | n+1, x => ∃ y, U y ∧ withinSteps U E root n y ∧ E y x

theorem ConnOn.distance (h : ConnOn U E) (hs : ∀ ⦃x y⦄, E x y → E y x) (hr : U root) :
    ∃ d, Dist U E root d := by
  let W := withinSteps U E root
  have reach : ∀ x, U x → ∃ n, W n x := by
    let f (x : α) : Prop := ∃ n, W n x
    have step : ∀ x, U x → ∀ y, E x y → f x → f y := by
      rintro x hx y e ⟨n,hx'⟩
      exact ⟨n+1,⟨x,hx,hx',e⟩⟩
    have same : ∀ x, U x → ∀ y, U y → E x y → (f x ↔ f y) :=
      fun x hx y hy e => ⟨step x hx y e,step y hy x (hs e)⟩
    exact fun x hx => (h f same root hr x hx).mp ⟨0,rfl⟩
  let d (x : α) := if hx : U x then Nat.find (reach x hx) else 0
  have hit : ∀ x, U x → W (d x) x := by
    intro x hx
    dsimp only [d]
    rw [dite_eq_left hx]
    exact Nat.find_spec (reach x hx)
  have least : ∀ x, U x → ∀ n, W n x → d x ≤ n := by
    intro x hx n hn
    dsimp only [d]
    rw [dite_eq_left hx]
    exact Nat.find_min' (reach x hx) hn
  refine ⟨d,Nat.eq_zero_of_le_zero (least root hr 0 rfl),?_,?_⟩
  · intro x hx y hy e
    exact least y hy (d x+1) ⟨x,hx,hit x hx,e⟩
  intro x hx hne
  have hdx := hit x hx
  cases hval : d x with
  | zero =>
    rw [hval] at hdx
    exact (hne hdx).elim
  | succ n =>
    rw [hval] at hdx
    change ∃ y, U y ∧ W n y ∧ E y x at hdx
    obtain ⟨y,hy,hy',e⟩ := hdx
    exact ⟨y,hy,hs e,Nat.lt_succ_of_le (least y hy n hy')⟩

/-- A parent at the root is defined to be the root itself. -/
structure Tree (V : Finset α) (E : α → α → Prop) (δ : Type*) [LinearOrder δ] where
  root : α
  valid : root ∈ V
  dad : α → α
  dep : α → δ
  fixed : dad root = root
  step : ∀ x ∈ V, x ≠ root → dad x ∈ V ∧ E x (dad x) ∧ dep (dad x) < dep x

namespace Tree
variable {V : Finset α} [LinearOrder δ] (T : Tree V E δ)

theorem build (hr : root ∈ V) (d : α → δ) (p : α → α → Prop)
    (down : ∀ x ∈ V, x ≠ root → ∃ y ∈ V, E x y ∧ d y < d x ∧ p x y) :
    ∃ T : Tree V E δ, T.root = root ∧ T.dep = d ∧
      ∀ x ∈ V, x ≠ root → p x (T.dad x) := by
  have sel : ∀ x, ∃ y, (x = root → y = root) ∧
      (x ∈ V → x ≠ root → y ∈ V ∧ E x y ∧ d y < d x ∧ p x y) := by
    intro x
    by_cases h : x ∈ V ∧ x ≠ root
    · obtain ⟨y,hy,e,hlt,hp⟩ := down x h.1 h.2
      exact ⟨y,fun he => (h.2 he).elim, fun _ _ => ⟨hy,e,hlt,hp⟩⟩
    exact ⟨root,fun _ => rfl, fun hv hn => (h ⟨hv,hn⟩).elim⟩
  obtain ⟨dad,hd⟩ := Classical.skolem.mp sel
  let A : Tree V E δ := ⟨root,hr,dad,d,(hd root).1 rfl,by
    intro x hx hne
    obtain ⟨hy,e,hl,_⟩ := (hd x).2 hx hne
    exact ⟨hy,e,hl⟩⟩
  exact ⟨A,rfl,rfl,fun x hx hne => ((hd x).2 hx hne).2.2.2⟩

theorem breadth (hr : root ∈ V) (h : ConnOn (· ∈ V) E) (hs : ∀ ⦃x y⦄, E x y → E y x) :
    ∃ T : Tree V E ℕ, T.root = root := by
  obtain ⟨d,hd⟩ := h.distance hs hr
  obtain ⟨A,ha,_⟩ := build (E := E) hr d (fun _ _ => True) (by
    intro x hx hne
    obtain ⟨y,hy,e,hlt⟩ := hd.back x hx hne
    exact ⟨y,hy,e,hlt,trivial⟩)
  exact ⟨A,ha⟩

theorem dad_mem (hx : x ∈ V) : T.dad x ∈ V := by
  by_cases he : x = T.root
  · rw [he,T.fixed]
    exact T.valid
  exact (T.step x hx he).1

theorem dad_le (hx : x ∈ V) : T.dep (T.dad x) ≤ T.dep x := by
  by_cases he : x = T.root
  · rw [he,T.fixed]
  exact (T.step x hx he).2.2.le

def Above (x y : α) : Prop := ∃ n : ℕ, T.dad^[n] y = x

theorem self (x : α) : T.Above x x := ⟨0,rfl⟩

theorem father (x : α) : T.Above (T.dad x) x := ⟨1,rfl⟩

theorem trans (h : T.Above x y) (g : T.Above y z) : T.Above x z := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  exact ⟨m+n,by rw [iterate_add_apply,hn,hm]⟩

theorem tail (h : T.Above x y) (hxy : x ≠ y) : T.Above x (T.dad y) := by
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (hxy hn.symm).elim
  | succ m => exact ⟨m,by rwa [iterate_succ_apply] at hn⟩

theorem chain (h : T.Above x z) (g : T.Above y z) : T.Above x y ∨ T.Above y x := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := g
  subst x y
  rcases le_total n m with h | h
  · exact Or.inl ⟨m-n,by rw [← iterate_add_apply,Nat.sub_add_cancel h]⟩
  exact Or.inr ⟨n-m,by rw [← iterate_add_apply,Nat.sub_add_cancel h]⟩

theorem above_mem (h : T.Above x y) (hy : y ∈ V) : x ∈ V := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact hy
  | succ n ih => rw [iterate_succ_apply']; exact T.dad_mem ih

theorem above_le (h : T.Above x y) (hy : y ∈ V) : T.dep x ≤ T.dep y := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (T.dad_le (T.above_mem ⟨n,rfl⟩ hy)).trans ih

theorem above_lt (h : T.Above x y) (hy : y ∈ V) (hne : x ≠ y) : T.dep x < T.dep y := by
  have hn : y ≠ T.root := by
    intro he
    obtain ⟨n,e⟩ := h
    exact hne (by rw [← e,he,iterate_fixed T.fixed])
  exact (T.above_le (T.tail h hne) (T.dad_mem hy)).trans_lt (T.step y hy hn).2.2

theorem rootAbove (hy : y ∈ V) : T.Above T.root y := by
  by_contra hn
  let B := V.filter fun v => ¬ T.Above T.root v
  have hb : B.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hn⟩⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image B T.dep hb
  obtain ⟨hvm,hvf⟩ := mem_filter.mp hv
  have hvr : v ≠ T.root := fun e => hvf (e ▸ T.self T.root)
  have hd : T.dad v ∈ B :=
    mem_filter.mpr ⟨T.dad_mem hvm,fun h => hvf (T.trans h (T.father v))⟩
  exact (T.step v hvm hvr).2.2.not_ge (hmin _ hd)

end Tree
end Net
