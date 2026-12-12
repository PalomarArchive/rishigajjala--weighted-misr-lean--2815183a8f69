module

public import Guillotine.Core
public import Guillotine.Strips

@[expose] public section

/-! Balanced searches on a finite set of vertical lines. A charge is made
only at the two endpoint search paths of a box. -/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical

lemma median_image {α : Type*} {S : Finset α} (f : α → ℝ) (e : S.Nonempty) :
    ∃ t : ℝ, (∃ z ∈ S, f z = t) ∧
      2 * (S.filter (fun x => f x < t)).card ≤ S.card ∧
      2 * (S.filter (fun x => t < f x)).card ≤ S.card := by
  let good := fun t : ℝ => 2 * (S.filter (fun x => t < f x)).card ≤ S.card
  obtain ⟨m,hm,max⟩ := S.exists_max_image f e
  have gm : good (f m) := by
    have z : S.filter (fun x => f m < f x) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx =>
        not_lt_of_ge (max _ (mem_filter.mp hx).1) (mem_filter.mp hx).2
    unfold good
    rw [z, card_empty]
    omega
  obtain ⟨p,hp,least⟩ := (S.filter (fun x => good (f x))).exists_min_image f
    ⟨m,mem_filter.mpr ⟨hm,gm⟩⟩
  refine ⟨f p, ⟨p,(mem_filter.mp hp).1,rfl⟩,?_,(mem_filter.mp hp).2⟩
  let A := S.filter fun x => f x < f p
  change 2*A.card ≤ _
  by_contra! fail
  obtain ⟨q,hq,prev⟩ := A.exists_max_image f (card_pos.mp (by omega))
  let B := S.filter fun x => f q < f x
  have dis : Disjoint A B := disjoint_left.mpr
    fun x hx hy => not_lt_of_ge (prev _ hx) (mem_filter.mp hy).2
  have c := card_le_card (show A ∪ B ⊆ S from union_subset (filter_subset _ _)
    (filter_subset _ _))
  rw [card_union_of_disjoint dis] at c
  have g : good (f q) := by change 2 * B.card ≤ _; omega
  exact not_lt.mpr (least q (mem_filter.mpr ⟨(mem_filter.mp hq).1,g⟩)) (mem_filter.mp hq).2

lemma median_exists {D : Finset ℝ} (e : D.Nonempty) : ∃ z, Median z D := by
  obtain ⟨_,⟨z,hz,rfl⟩,a,b⟩ := median_image id e
  exact ⟨z,hz,a,b⟩

structure Search (D : Finset ℝ) (P : ℝ → Finset ℝ) : Prop where
  sub : ∀ e, P e ⊆ D
  bound : ∀ e, (P e).card ≤ D.card.size
  common : ∀ I : Iv, (∃ x ∈ D, I.Hit x) →
    ∃ p ∈ D, I.Hit p ∧ ∀ e, I.Hit e → p ∈ P e

theorem search_exists (D : Finset ℝ) : ∃ P, Search D P := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h | hn
    · subst D
      refine ⟨fun _ => ∅, ?_,?_,?_⟩ <;> simp
    obtain ⟨p,pm,pl,pr⟩ := median_exists hn
    let L := D.filter (· < p)
    let R := D.filter (p < ·)
    have ls : L ⊂ D := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨p,pm,fun e => lt_irrefl p (mem_filter.mp e).2⟩
    have rs : R ⊂ D := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨p,pm,fun e => lt_irrefl p (mem_filter.mp e).2⟩
    obtain ⟨P,hP⟩ := ih L ls
    obtain ⟨Q,hQ⟩ := ih R rs
    refine ⟨fun e => insert p (if e < p then P e else Q e), ?_,?_,?_⟩
    · intro e
      apply insert_subset pm
      split
      · exact Subset.trans (hP.sub _) ls.1
      · exact Subset.trans (hQ.sub _) rs.1
    · intro e
      apply le_trans (card_insert_le _ _)
      split
      · exact (Nat.add_le_add_right (hP.bound e) 1).trans (digit_drop pl (card_pos.mpr hn))
      · exact (Nat.add_le_add_right (hQ.bound e) 1).trans (digit_drop pr (card_pos.mpr hn))
    · rintro I ⟨x,xd,xh⟩
      by_cases u : I.Hit p
      · exact ⟨p,pm,u,fun _ _ => mem_insert_self _ _⟩
      rcases le_or_gt I.r p with h|h
      · obtain ⟨s,hs,st,here⟩ := hP.common I
          ⟨x,mem_filter.mpr ⟨xd,xh.2.trans_le h⟩,xh⟩
        refine ⟨s,ls.1 hs,st,fun e he => mem_insert_of_mem ?_⟩
        rw [ite_eq_left (he.2.trans_le h)]
        exact here _ he
      · have h' : p ≤ I.l := le_of_not_gt fun z => u ⟨z,h⟩
        obtain ⟨s,hs,st,here⟩ := hQ.common I
          ⟨x,mem_filter.mpr ⟨xd,h'.trans_lt xh.1⟩,xh⟩
        refine ⟨s,rs.1 hs,st,fun e he => mem_insert_of_mem ?_⟩
        rw [ite_eq_right (not_lt.mpr (h'.trans he.1.le))]
        exact here _ he

def sides (B : Finset Rect) : Finset ℝ :=
  B.image (fun a => a.x.l) ∪ B.image (fun a => a.x.r)

theorem sides_bound (B : Finset Rect) : (sides B).card ≤ 2 * B.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

variable {B C : Finset Rect} {D : Finset ℝ} {F : Rect → Finset Rect}
  {S : Finset Rect} {W Q A : Rect} {P : ℝ → Finset ℝ}
lemma Local.sides_clean (v : Local B C) {p : ℝ} (hp : p ∈ sides B)
    (a : A ∈ B) : ¬ A.x.Hit p := by
  intro g
  rcases mem_union.mp hp with h|h
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    by_cases eq : A = d
    · subst d
      exact lt_irrefl _ g.1
    exact (show A.x.Meets d.x from ⟨g.1.trans d.x.pos,g.2⟩).near (v.flat a hd eq)
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    by_cases eq : A = d
    · subst d
      exact lt_irrefl _ g.2
    exact (show A.x.Meets d.x from ⟨g.1,d.x.pos.trans g.2⟩).near (v.flat a hd eq)

lemma Witness.needs_side (u : Witness B C F S W) (v : Local B C) (w : Stored C F) :
    ∃ x ∈ sides B, W.x.Hit x := by
  obtain ⟨a,ha,g⟩ := u.active
  rcases (u.x.within _ g).meets.endpoint (u.row_narrow v w ha g) with h|h
  · exact ⟨a.x.l,mem_union_left _ (mem_image_of_mem _ ha),h⟩
  · exact ⟨a.x.r,mem_union_right _ (mem_image_of_mem _ ha),h⟩

/-- If the obstruction crosses a line from D with no row member crossing
any such line, it witnesses a charge at a child endpoint inside the obstruction. -/
lemma Witness.charge (u : Witness B C F S W) (v : Local B C) (w : Stored C F)
    (s : Search D P) (e : ∃ x ∈ D, W.x.Hit x)
    (clean : ∀ {a}, a ∈ B → ∀ {x}, x ∈ D → ¬ a.x.Hit x) :
    ∃ q ∈ C, ∃ a ∈ F q, a ∈ S ∧ ∃ p ∈ D, a.x.Hit p ∧
      ∃ z, (z = q.x.l ∨ z = q.x.r) ∧ W.x.Hit z ∧ p ∈ P z := by
  obtain ⟨p,hp,pw,all⟩ := s.common W.x e
  obtain ⟨a,ha,ap⟩ := u.x.cover _ pw
  rcases mem_union.mp (u.sub ha) with b|f
  · exact False.elim (clean b hp ap)
  obtain ⟨q,hq,g⟩ := mem_biUnion.mp f
  refine ⟨q,hq,a,g,ha,p,hp,ap,?_⟩
  rcases u.endpoint v w hq g ha with l|r
  · exact ⟨_,Or.inl rfl,l,all _ l⟩
  · exact ⟨_,Or.inr rfl,r,all _ r⟩

end Guillotine
