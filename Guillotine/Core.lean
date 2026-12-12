module

public import Guillotine.Geometry

@[expose] public section

/-!
A finite obstruction has more than one rectangle and covers both open projections
of its bounding box. Any clean cut has to put the entire obstruction on one side.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
variable {f : Rect → Iv} {S U : Finset Rect} {J : Iv} {W A Q : Rect} {p : ℝ}

structure Solid (f : Rect → Iv) (S : Finset Rect) (J : Iv) : Prop where
  within : ∀ a ∈ S, (f a).Inside J
  cover : ∀ p, J.Hit p → ∃ a ∈ S, (f a).Hit p

structure Core (S : Finset Rect) (W : Rect) : Prop where
  many : 1 < S.card
  x : Solid Rect.x S W.x
  y : Solid Rect.y S W.y

lemma Core.within (c : Core S W) (a : A ∈ S) : A.Within W :=
  ⟨c.x.within _ a,c.y.within _ a⟩

lemma core_support (f : Rect → Iv) (S : Finset Rect) (ne : S.Nonempty)
    (fail : ¬Sep S) (small : ∀ T, T ⊂ S → Sep T)
    (join : ∀ U V t, SplitAt f t U V → Sep U → Sep V → Sep (U ∪ V)) :
    ∃ J, Solid f S J := by
  obtain ⟨L,hL,lo⟩ := S.exists_min_image (fun a => (f a).l) ne
  obtain ⟨R,hR,hi⟩ := S.exists_max_image (fun a => (f a).r) ne
  refine ⟨⟨(f L).l, (f R).r, (f L).pos.trans_le (hi _ hL)⟩,?_,?_⟩
  · exact fun a ha => ⟨lo _ ha,hi _ ha⟩
  · intro p hp
    change (f L).l < p ∧ p < (f R).r at hp
    by_contra! g
    let U := S.filter fun a => (f a).r ≤ p
    let V := S.filter fun a => p ≤ (f a).l
    have uu : U ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨R,hR, fun x => (not_le.mpr hp.2) (mem_filter.mp x).2⟩
    have vv : V ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨L,hL, fun x => (not_le.mpr hp.1) (mem_filter.mp x).2⟩
    have c : SplitAt f p U V :=
      ⟨fun _ e => (mem_filter.mp e).2,fun _ e => (mem_filter.mp e).2⟩
    apply fail
    apply (join U V p c (small _ uu) (small _ vv)).sub
    intro a ha
    by_cases h : (f a).r ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    have k : p ≤ (f a).l := le_of_not_gt fun e => g a ha ⟨e,lt_of_not_ge h⟩
    exact mem_union_right _ (mem_filter.mpr ⟨ha,k⟩)

theorem obstruction (fail : ¬Sep U) : ∃ S ⊆ U, ∃ W, Core S W ∧ ¬Sep S := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases m : ∀ T, T ⊂ U → Sep T
    · have big : 1 < U.card := lt_of_not_ge (fun x => fail (Sep.leaf x))
      have ne := card_pos.mp (Nat.zero_lt_of_lt big)
      obtain ⟨J,v⟩ := core_support Rect.x U ne fail m
        (fun _ _ t c u w => Sep.vertical t c u w)
      obtain ⟨K,z⟩ := core_support Rect.y U ne fail m
        (fun _ _ t c u w => Sep.horizontal t c u w)
      exact ⟨U,Subset.rfl,⟨J,K⟩,⟨big,v,z⟩,fail⟩
    push Not at m
    obtain ⟨T,hT,f⟩ := m
    obtain ⟨S,s,w⟩ := ih T hT f
    exact ⟨S,Subset.trans s hT.1,w⟩

/-- A projection interval which contains some members and is disjoint from
the others gives a clean cut. -/
lemma Solid.noIsolation {I : Iv} (s : Solid f S J)
    (yes : ∃ a ∈ S, (f a).Inside I) (no : ∃ a ∈ S, (f a).Away I)
    (d : ∀ a ∈ S, (f a).Inside I ∨ (f a).Away I) : False := by
  obtain ⟨a,ha,ai⟩ := yes
  obtain ⟨b,hb,bi⟩ := no
  have aj := s.within _ ha
  have bj := s.within _ hb
  have ap := (f a).pos
  have bp := (f b).pos
  rcases bi with h|h
  · have m : J.Hit I.l := ⟨(bj.1.trans_lt bp).trans_le h,
      (ai.1.trans_lt ap).trans_le aj.2⟩
    obtain ⟨c,hc,cl,cr⟩ := s.cover _ m
    rcases d _ hc with hd | (hd|hd)
    · exact not_le.mpr cl hd.1
    · exact not_le.mpr cr hd
    · exact (not_lt.mpr (I.pos.le.trans hd)) cl
  · have m : J.Hit I.r := ⟨(aj.1.trans_lt ap).trans_le ai.2,
      (h.trans_lt bp).trans_le bj.2⟩
    obtain ⟨c,hc,cl,cr⟩ := s.cover _ m
    rcases d _ hc with hd | (hd|hd)
    · exact not_le.mpr cr hd.2
    · exact (not_lt.mpr (hd.trans I.pos.le)) cr
    · exact not_le.mpr cl hd

lemma Core.notSpan (c : Core S W)
    (yes : ∃ a ∈ S, a.Within Q) (no : ∃ a ∈ S, a.Apart Q)
    (d : ∀ a ∈ S, a.Within Q ∨ a.Apart Q) : ¬W.x.Inside Q.x := by
  intro span
  have get : ∀ a ∈ S, a.Apart Q → a.y.Away Q.y :=
    fun a ha h => h.y ((c.x.within _ ha).trans span).meets
  obtain ⟨a,ha,h⟩ := yes
  obtain ⟨b,hb,k⟩ := no
  exact c.y.noIsolation ⟨a,ha,h.2⟩ ⟨b,hb,get b hb k⟩
    (fun z hz => (d z hz).imp And.right (get z hz))

lemma Core.noWide (c : Core S W) (pk : Packing S) (a : A ∈ S) :
    ¬ W.x.Inside A.x := by
  have ex : ∃ d ∈ S, d ≠ A := by
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp c.many
    by_cases e : u = A
    · exact ⟨v,hv,e ▸ ne.symm⟩
    · exact ⟨u,hu,e⟩
  obtain ⟨d,hd,ne⟩ := ex
  apply c.notSpan ⟨A,a,Rect.Within.refl _⟩ ⟨d,hd,pk d hd A a ne⟩
  intro z hz
  by_cases k : z = A
  · exact Or.inl (k ▸ Rect.Within.refl _)
  · exact Or.inr (pk z hz A a k)

lemma Iv.Meets.endpoint {I J : Iv} (m : I.Meets J) (g : ¬J.Inside I) : J.Hit I.l ∨ J.Hit I.r := by
  by_cases a : J.l < I.l
  · exact Or.inl ⟨a,m.1⟩
  exact Or.inr ⟨m.2,lt_of_not_ge (fun e => g ⟨le_of_not_gt a,e⟩)⟩

/-- Pushing one bounding interval inside another if neither endpoint can
lie strictly inside it. -/
lemma Iv.inside_of_no_ends {I J : Iv} (m : J.Meets I)
    (l : ¬J.Hit I.l) (r : ¬J.Hit I.r) : J.Inside I :=
  by_contra fun h => (m.swap.endpoint h).elim l r

/-- Conditions for arbitrary subpackings placed in child boxes. -/
structure Local (A C : Finset Rect) : Prop where
  row : ∃ t, ∀ a ∈ A, a.y.Hit t
  pack : Packing A
  sep : Sep C
  miss : ∀ a ∈ A, ∀ q ∈ C, a.Apart q

variable {B C : Finset Rect} {F : Rect → Finset Rect}
lemma Local.sub (v : Local B C) (e : U ⊆ B) : Local U C := by
  obtain ⟨t,ht⟩ := v.row
  exact ⟨⟨t,fun a ha => ht a (e ha)⟩,v.pack.sub e,v.sep,fun a ha => v.miss a (e ha)⟩

lemma Local.flat (v : Local B C) (a : A ∈ B) {D : Rect} (d : D ∈ B)
    (n : A ≠ D) : A.x.Away D.x := by
  obtain ⟨t,ht⟩ := v.row
  exact (v.pack A a D d n).x ((ht _ a).meets (ht _ d))

lemma Local.classify (v : Local B C) (w : Stored C F)
    (s : S ⊆ B ∪ C.biUnion F) (q : Q ∈ C) :
    ∀ a ∈ S, a.Within Q ∨ a.Apart Q := by
  intro a ha
  rcases mem_union.mp (s ha) with b|f
  · exact Or.inr (v.miss a b Q q)
  obtain ⟨d,hd,g⟩ := mem_biUnion.mp f
  by_cases k : d = Q
  · subst d
    exact Or.inl (w _ hd a g)
  exact Or.inr ((v.sep.packing d hd Q q k).sub (w _ hd a g))

structure Witness (B C : Finset Rect) (F : Rect → Finset Rect) (S : Finset Rect)
    (W : Rect) : Prop extends Core S W where
  sub : S ⊆ B ∪ C.biUnion F
  active : ∃ a ∈ B, a ∈ S

theorem getWitness (v : Local B C) (w : Stored C F) (g : ∀ q ∈ C, Sep (F q))
    (n : ¬Sep (B ∪ C.biUnion F)) : ∃ S W, Witness B C F S W := by
  classical
  obtain ⟨S,s,W,h,fail⟩ := obstruction n
  refine ⟨S,W,h,s,?_⟩
  by_contra! e
  apply fail
  exact (v.sep.compose w g).sub fun a ha =>
    (mem_union.mp (s ha)).resolve_left (fun b => e a b ha)

lemma Witness.endpoint (h : Witness B C F S W) (v : Local B C) (w : Stored C F)
    (q : Q ∈ C) (a : A ∈ F Q) (s : A ∈ S) : W.x.Hit Q.x.l ∨ W.x.Hit Q.x.r := by
  obtain ⟨d,hb,hs⟩ := h.active
  have aw := (w _ q A a)
  exact ((h.x.within A s).meets.swap.up aw.1).swap.endpoint
    (h.toCore.notSpan ⟨A,s,aw⟩ ⟨d,hs,v.miss _ hb _ q⟩ (v.classify w h.sub q))

lemma Witness.row_narrow (h : Witness B C F S W) (v : Local B C) (w : Stored C F)
    (a : A ∈ B) (s : A ∈ S) : ¬ W.x.Inside A.x := by
  have d : ∀ z ∈ S, z ≠ A → z.Apart A := by
    intro z hz ne
    rcases mem_union.mp (h.sub hz) with b|g
    · exact v.pack _ b _ a ne
    obtain ⟨q,hq,f⟩ := mem_biUnion.mp g
    exact (v.miss A a q hq).swap.sub (w _ hq z f)
  obtain ⟨u,hu,z,hz,ne⟩ := one_lt_card.mp h.many
  have ex : ∃ e ∈ S, e.Apart A := by
    by_cases k : u = A
    · exact ⟨z,hz,d z hz (k ▸ ne.symm)⟩
    · exact ⟨u,hu,d u hu k⟩
  apply h.toCore.notSpan ⟨A,s,Rect.Within.refl _⟩ ex
  intro z hz
  by_cases k : z = A
  · exact Or.inl (k ▸ Rect.Within.refl _)
  exact Or.inr (d _ hz k)

end Guillotine
