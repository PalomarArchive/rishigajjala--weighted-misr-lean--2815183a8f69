module

public import Guillotine.Low
public import Guillotine.LinePlans

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

namespace Paint
variable {k d c : ℕ} {A B C D S : Finset Rect} {q a : Rect}
  {σ J : Type} {ok : σ → Prop} {allow : σ → Fin c → Rect → Prop}
  {s t : σ} {f : J → Fin c} {U : J → Finset Rect} {X Y : J → Cuts}

/-! A long height list activates the three plans for a horizontal line.
Every child protected by that line inherits a short black set and
receives no additional cuts. Each other child loses half the heights. -/
variable {v : Book} {z : ℝ}

theorem highNext (g : Good k v) (high : 14 < v.H.card)
    (med : ∀ I : Iv, ¬I.Hit z → 2*(trace v.H I).card ≤ v.H.card)
    (f : Fin 3 → Fin 20) (X Y : Fin 3 → Cuts) (q : Rect)
    (bound : ∀ j, (X j q).card ≤ 4 * hgt k ∧ (Y j q).card ≤ 2 ∧
        (q.y.Hit z → X j q = ∅ ∧ Y j q = ∅)) :
    Pass (Good k) may v q f X Y := by
  let V := inside v.B q.x.l q.x.r
  let N := univ.biUnion fun j => X j q
  let D := V ∪ N
  let R := inside v.R q.x.l q.x.r \ D
  let K := univ.biUnion fun j => tint (f j) (Y j q)
  let H := trace v.H q.y ∪ K
  have vr : V.card < width k :=
    (card_filter_le _ _).trans_lt (g.thin high)
  have n : N.card ≤ 3*(4*hgt k) := size3 _ (fun j => (bound j).1)
  have b : D.card ≤ 2 * width k := by
    have t : D.card ≤ V.card + N.card := card_union_le _ _
    unfold width at vr ⊢
    omega
  have r : R.card ≤ 2*k :=
    (card_le_card (Subset.trans sdiff_subset (filter_subset _ _))).trans g.red
  have p : K.card ≤ 3*2 := size3 _ (fun j => (tint_size _ _).trans (bound j).2.1)
  have h : H.card ≤ 16 ∧ (14 < H.card → D.card < width k) := by
    by_cases hit : q.y.Hit z
    · have nx : N = ∅ := by ext x; simp [N,fun j => ((bound j).2.2 hit).1]
      have ny : K = ∅ := by ext x; simp [K,tint,fun j => ((bound j).2.2 hit).2]
      have t := (trace_size v.H q.y).trans g.ht
      simpa only [D,H,nx,ny,union_empty] using
        (show (trace v.H q.y).card ≤ 16 ∧
          (14 < (trace v.H q.y).card → V.card < width k) from ⟨t,fun _ => vr⟩)
    · have u := (med _ hit).trans g.ht
      have t : H.card ≤ (trace v.H q.y).card + K.card := card_union_le _ _
      have l : H.card ≤ 14 := by omega
      exact ⟨l.trans (by decide),fun a => False.elim (a.not_ge l)⟩
  let t : Book := ⟨D,R,v.ink,H⟩
  have dj : Disjoint D R :=
    disjoint_left.mpr fun _ m w => (mem_sdiff.mp w).2 m
  refine ⟨t,⟨dj,Safe.thin (Nat.size_le_size r) b,r,h.1,h.2⟩,?_,?_⟩
  · intro i a win ok
    exact ⟨avoid_parent win.1 (avoid_of_subset ok.1 subset_union_left),
      fun eq => avoid_parent win.1 (avoid_sdiff ok.1 (ok.2.1 eq)),
      Free.up ok.2.2 win.2⟩
  · intro j a _ ok
    have nx : X j q ⊆ D := Subset.trans (subset_biUnion_of_mem
      (fun j => X j q) (mem_univ j)) subset_union_right
    have ny : tint (f j) (Y j q) ⊆ H := Subset.trans (subset_biUnion_of_mem
      (fun j => tint (f j) (Y j q)) (mem_univ j)) subset_union_right
    exact ⟨avoid_of_subset ok.1 nx, Free.avoid ok.2.2 ny⟩

theorem highStep (loc : Local A C) (sm : A.card ≤ k) (g : Good k v)
    (high : 14 < v.H.card) : Step (defer k) (Good k) may v A C := by
  have sub : clean A v ⊆ A := filter_subset _ _
  obtain ⟨z,med⟩ := median_tag v.H
  obtain ⟨f,inj,newly⟩ := g.choices
  obtain ⟨U,X,Y,p,cover,counts⟩ := linePlans (loc.sub sub) ((card_le_card sub).trans sm) z
  have budget : (A \ clean A v).card ≤ defer k :=
    loss loc g Subset.rfl (by simp)
  apply assign (U := U) (X := X) (Y := Y) loc sdiff_subset budget inj
  · exact fun j => ⟨Subset.trans (p j).1 sub,(p j).2⟩
  · exact fun j _ m => newly j _ (mem_filter.mp ((p j).1 m)).2
  · intro a ha
    by_cases e : a ∈ clean A v
    · exact .inr (cover a e)
    · exact .inl (mem_sdiff.mpr ⟨ha,e⟩)
  · exact fun q m => highNext g high med f X Y q (counts q m)

theorem step (loc : Local A C) (sm : A.card ≤ k) (v : Book) (g : Good k v) :
    Step (defer k) (Good k) may v A C := by
  rcases le_or_gt v.H.card 14 with e|e
  · exact lowStep loc sm g e
  · exact highStep loc sm g e

def empty : Book := ⟨∅,∅,0,∅⟩

theorem empty_good (k : ℕ) : Good k empty := by
  refine ⟨by simp [empty],Safe.thin ?_ ?_,by simp [empty],by simp [empty],by simp [empty]⟩
  · simp [empty]
  · simp [empty]

theorem one_round (r : Rows k S) : Painted (defer k) may empty S :=
  traverse step r (empty_good k)

end Paint

end Guillotine
