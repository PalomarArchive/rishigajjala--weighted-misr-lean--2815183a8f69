module

public import Guillotine.Tags
public import Guillotine.Ordinary
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

namespace Paint
variable {k d c : ℕ} {A B C D S : Finset Rect} {q a : Rect}
  {σ J : Type} {ok : σ → Prop} {allow : σ → Fin c → Rect → Prop}
  {s t : σ} {f : J → Fin c} {U : J → Finset Rect} {X Y : J → Cuts}

/-! Restrictions on a color at an intermediate node. A black mark
excludes a rectangle in every color this round. A red mark can forbid
only its own color. Heights carry individual color tags. -/
structure Book where
  B : Finset ℝ
  R : Finset ℝ
  ink : Fin 20
  H : Tags 20

structure Good (k : ℕ) (v : Book) : Prop where
  sep : Disjoint v.B v.R
  safe : Safe (width k) (hgt k) v.B v.R
  red : v.R.card ≤ 2*k
  ht : v.H.card ≤ 16
  thin : 14 < v.H.card → v.B.card < width k

def may (v : Book) (i : Fin 20) (a : Rect) :=
  Avoid a.x v.B ∧ (i = v.ink → Avoid a.x v.R) ∧ Free v.H i a.y

def defer (k : ℕ) := 4 * width k * (hgt k + 1) + 1

variable {v : Book} {i : Fin 20}

lemma Good.choices (g : Good k v) :
    ∃ f : Fin 3 → Fin 20, Function.Injective f ∧
      ∀ j a, Avoid a.x v.B → may v (f j) a := by
  let bad := insert v.ink (v.H.image Prod.snd)
  have b : bad.card ≤ 17 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans g.ht) 1)
  obtain ⟨f,u,h⟩ := fresh (bad := bad) (n := 3) (Nat.add_le_add_right b 3)
  exact ⟨f,u,fun j a keep => ⟨keep,fun eq =>
    False.elim (h j (mem_insert.mpr (.inl eq))),
    free_of_new (fun m => h j (mem_insert_of_mem m)) a.y⟩⟩

theorem lowNext {x y : Finset ℝ} (low : v.H.card ≤ 14)
    (n : Next k v.B v.R q x y) (i : Fin 20) :
    ∃ t, Good k t ∧ (∀ j a, a.Within q → may t j a → may v j a) ∧
      ∀ a, a.Within q → may t i a → Avoid a.x x ∧ Avoid a.y y := by
  obtain ⟨B,R,d,g,r,b,h,hint⟩ := n
  let H := trace v.H q.y ∪ tint i y
  have small : (trace v.H q.y).card ≤ 14 := (trace_size _ _).trans low
  have bound : H.card ≤ 14 + y.card := (card_union_le _ _).trans
    (Nat.add_le_add small (tint_size i y))
  rcases hint with ⟨_,z,xs⟩|⟨few,old,xs,ys⟩
  · have m : H.card ≤ 14 := by simpa only [z,card_empty,add_zero] using bound
    let t : Book := ⟨B,R,v.ink,H⟩
    refine ⟨t,⟨d,g,r,m.trans (by decide),fun h => False.elim (h.not_ge m)⟩,?_,?_⟩
    · intro j a win ok
      exact ⟨avoid_parent win.1 (avoid_of_subset ok.1 b), fun eq =>
        avoid_parent win.1 (avoid_of_subset (avoid_union ok.1 (ok.2.1 eq)) h),
        Free.up ok.2.2 win.2⟩
    · intro a _ ok
      exact ⟨avoid_of_subset ok.1 xs,Free.avoid ok.2.2 subset_union_right⟩
  · let t : Book := ⟨B,R,i,H⟩
    have m : H.card ≤ 16 := bound.trans (Nat.add_le_add_left ys _)
    refine ⟨t,⟨d,g,r,m,fun _ => few⟩,?_,?_⟩
    · intro j a win ok
      refine ⟨avoid_parent win.1 (avoid_of_subset ok.1 b),fun _ => ?_,Free.up ok.2.2 win.2⟩
      apply avoid_parent win.1
      rw [old]
      exact avoid_empty _
    · intro a _ ok
      exact ⟨avoid_of_subset (avoid_union ok.1 (ok.2.1 rfl)) xs,
        Free.avoid ok.2.2 subset_union_right⟩

def clean (A : Finset Rect) (v : Book) := A.filter fun a => Avoid a.x v.B

lemma loss (loc : Local A C) (g : Good k v) (s : B ⊆ clean A v)
    (cost : (clean A v \ B).card ≤ v.B.card + 1) :
    (A \ B).card ≤ defer k := by
  have sub : clean A v ⊆ A := filter_subset _ _
  have e := card_sdiff_add_card_eq_card sub
  have f := card_sdiff_add_card_eq_card s
  have i := card_sdiff_add_card_eq_card (Subset.trans s sub)
  have h : (A \ clean A v).card ≤ v.B.card := Ordinary.row_loss loc _
  have t := g.safe.bound
  unfold defer
  rw [show 4 * width k * (hgt k + 1) = 2 * (2 * width k * (hgt k + 1)) by ring]
  omega

theorem lowStep (loc : Local A C) (sm : A.card ≤ k) (g : Good k v)
    (low : v.H.card ≤ 14) : Step (defer k) (Good k) may v A C := by
  have sub : clean A v ⊆ A := filter_subset _ _
  obtain ⟨U,X,Y,u,n,p,m⟩ := ordinaryPlans (loc.sub sub) ((card_le_card sub).trans sm)
    g.sep g.safe g.red (fun _ e => (mem_filter.mp e).2)
  obtain ⟨f,_,useNew⟩ := g.choices
  apply assign_one (i := f 0) loc sdiff_subset (loss loc g u n) (Subset.trans u sub) p
    (fun a ma => useNew 0 a (mem_filter.mp (u ma)).2)
  · intro a ma
    by_cases yes : a ∈ U
    · exact .inr yes
    · exact .inl (mem_sdiff.mpr ⟨ma,yes⟩)
  · exact fun _ mq => lowNext low (m _ mq) _

end Paint

end Guillotine
