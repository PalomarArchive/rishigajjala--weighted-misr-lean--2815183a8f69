module

public import Guillotine.LineLevels

@[expose] public section

/-!
# Ruling out an inseparable subfamily

The first search confines an obstruction to one star span. Its common
level then excludes all protected fillings. The second search, on row
sides, contradicts the existence of the remaining obstruction.
-/
noncomputable section
namespace Guillotine.Line
open Finset
open scoped Classical

abbrev Path := ℝ → Finset ℝ

def mask (P : Finset Rect) (Z : Path) : Cuts := fun q =>
  if q ∈ P then ∅ else Z q.x.l ∪ Z q.x.r

def both (U V : Path) : Path := fun x => U x ∪ V x

variable {B P C S : Finset Rect} {F : Rect → Finset Rect} {U Z : Path}
  {W q a : Rect} {z y : ℝ}

lemma mask_count {n : ℕ} (h : ∀ x, (Z x).card ≤ n) (q : Rect) :
    (mask P Z q).card ≤ 2*n := by
  rw [mask]
  split
  · exact Nat.zero_le _
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h _) (h _))

lemma mask_contains (out : q ∉ P) (e : z = q.x.l ∨ z = q.x.r) (m : y ∈ Z z) :
    y ∈ mask P Z q := by
  rw [mask,ite_eq_right out]
  rcases e with rfl | rfl
  · exact mem_union_left _ m
  exact mem_union_right _ m

lemma located {r : Rect} {I : Iv} (w : Stored C F) (u : Witness B C F S W)
    (inside : W.x.Inside I) (hq : q ∈ C) (hr : r ∈ F q) (hs : r ∈ S) :
    q.x.Meets I := (w _ hq _ hr).1.meets.swap.up ((u.x.within _ hs).trans inside)

namespace View

variable (V : View B P)

private lemma confined (u : Witness B C F S W) (v : Local B C) (w : Stored C F)
    (paths : Search V.edges U) (ha : a ∈ B) (hs : a ∈ S)
    (avoid : ∀ q ∈ C, ∀ b ∈ F q, Avoid b.x (mask P (both U Z) q)) :
    W.x.Inside (V.span a) := by
  have clean : ∀ {a}, a ∈ B → ∀ {x}, x ∈ V.edges → ¬a.x.Hit x :=
    fun {_} h {_} e => V.clean (mem_union_left _ h) e
  have misses : ∀ x ∈ V.edges, ¬W.x.Hit x := by
    intro x hx hit
    obtain ⟨q,hq,b,hb,_,y,hy,by',z,e,_,p⟩ := u.charge v w paths ⟨x,hx,hit⟩ clean
    by_cases hp : q ∈ P
    · exact V.clean (mem_union_right _ hp) hy (by'.up (w _ hq _ hb).1)
    exact avoid _ hq _ hb y (mask_contains (Z := both U Z) hp e (mem_union_left _ p)) by'
  have meets := (u.x.within _ hs).meets.swap.up (V.contains _ ha)
  exact Iv.inside_of_no_ends meets (misses _ (V.left ha)) (misses _ (V.right ha))

private lemma no_protected (u : Witness B C F S W) (v : Local B C) (w : Stored C F)
    (ha : a ∈ B) (hs : a ∈ S) (inside : W.x.Inside (V.span a))
    (avoid : ∀ r ∈ C, ∀ b ∈ F r, Avoid b.y (mask P V.levels r))
    (hq : q ∈ C) {d : Rect} (hd : d ∈ F q) (ds : d ∈ S) : q ∉ P := by
  intro hp
  have meet := located w u inside hq hd ds
  have split := V.split _ ha
  have own := (V.contains _ ha).meets
  have hit := (split a ha q hp own meet).hit (u.y.within _ hs)
    (w _ hq _ hd).2 (u.y.within _ ds)
  obtain ⟨b,hb,cross⟩ := u.y.cover _ hit
  rcases mem_union.mp (u.sub hb) with row | filling
  · exact (split b row q hp ((u.x.within _ hb).trans inside).meets meet).left cross
  obtain ⟨r,hr,br⟩ := mem_biUnion.mp filling
  by_cases rp : r ∈ P
  · exact (split a ha r rp own (located w u inside hr br hb)).right
      (cross.up (w _ hr _ br).2)
  have charge : V.cut (V.span a) ∈ mask P V.levels r := by
    rcases u.endpoint v w hr br hb with e | e
    · exact mask_contains rp (.inl rfl) (V.level_mem ha (e.up inside))
    exact mask_contains rp (.inr rfl) (V.level_mem ha (e.up inside))
  exact avoid _ hr _ br _ charge cross

lemma valid_plan (v : Local B C) (paths : Search V.edges U) (sidesPath : Search (sides B) Z) :
    Plan B C (mask P (both U Z)) (mask P V.levels) := by
  intro F w g avoid
  by_contra fail
  obtain ⟨S,W,u⟩ := getWitness v w g fail
  obtain ⟨a,ha,hs⟩ := u.active
  have inside := V.confined u v w paths ha hs (Z := Z)
    (fun r hr b hb => (avoid r hr b hb).1)
  obtain ⟨q,hq,d,hd,ds,y,_,hit,z,e,_,path⟩ := u.charge v w sidesPath
    (u.needs_side v w) (fun {_} h {_} p => v.sides_clean p h)
  have out := V.no_protected u v w ha hs inside (fun r hr b hb => (avoid r hr b hb).2)
    hq hd ds
  exact (avoid _ hq _ hd).1 y (mask_contains (Z := both U Z) out e
    (mem_union_right _ path)) hit

end View
end Guillotine.Line
