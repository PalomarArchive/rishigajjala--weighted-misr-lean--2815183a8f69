module

public import Guillotine.Search

@[expose] public section

/-! At a prescribed horizontal line, the protected boxes form a second row.
This file checks the three classes in the two-row overlap graph. -/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical

def Flat (B : Finset Rect) : Prop :=
  ∀ a ∈ B, ∀ d ∈ B, a ≠ d → a.x.Away d.x

def AtMostOne (B P : Finset Rect) : Prop :=
  ∀ a ∈ B, ∀ p ∈ P, ∀ q ∈ P, a.x.Meets p.x → a.x.Meets q.x → p = q

def Large (P : Finset Rect) (A : Rect) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, A.x.Meets p.x ∧ A.x.Meets q.x ∧ p ≠ q

variable {B P C : Finset Rect} {a d p q : Rect}

lemma Flat.eq (h : Flat B) (ha : a ∈ B) (hd : d ∈ B)
    (m : a.x.Meets d.x) : a = d :=
  by_contra fun ne => m.near (h _ ha _ hd ne)

lemma Flat.order (h : Flat B) (ha : a ∈ B) (hd : d ∈ B)
    (lt : a.x.l < d.x.l) : a.x.r ≤ d.x.l :=
  (h _ ha _ hd (by rintro rfl; exact lt_irrefl _ lt)).resolve_right
    (not_le.mpr (lt.trans d.x.pos))

lemma Flat.tie (h : Flat B) (ha : a ∈ B) (hd : d ∈ B)
    (et : a.x.l = d.x.l) : a = d :=
  h.eq ha hd ⟨et.trans_lt d.x.pos,et.symm.trans_lt a.x.pos⟩

lemma Local.isFlat (h : Local B C) : Flat B := fun _ u _ v n => h.flat u v n

lemma Large.notInside (u : Large P a) (f : Flat P) (g : p ∈ P) :
    ¬a.x.Inside p.x := by
  intro e
  obtain ⟨q,hq,r,hr,m,n,ne⟩ := u
  have e₁ := f.eq hq g (m.swap.up e)
  have e₂ := f.eq hr g (n.swap.up e)
  exact ne (e₁.trans e₂.symm)

def rank (B P : Finset Rect) (a : Rect) : ℕ :=
  (B.filter fun d => Large P d ∧ d.x.l < a.x.l).card

lemma rank_adjacent (f : Flat B) (g : Flat P) (h : p ∈ P)
    (ha : a ∈ B) (hd : d ∈ B) (l : a.x.l < d.x.l)
    (la : Large P a) (am : p.x.Meets a.x) (dm : p.x.Meets d.x) :
    rank B P d = rank B P a + 1 := by
  have no : ∀ z ∈ B, a.x.l < z.x.l → z.x.l < d.x.l → ¬Large P z := by
    intro z hz e e' w
    exact w.notInside g h ⟨am.1.le.trans (f.order ha hz e),
      (f.order hz hd e').trans dm.2.le⟩
  let U := B.filter fun z => Large P z ∧ z.x.l < a.x.l
  have eq : (B.filter fun z => Large P z ∧ z.x.l < d.x.l) = insert a U := by
    ext z
    simp only [mem_filter, mem_insert, U]
    constructor
    · rintro ⟨hz,large,sm⟩
      rcases lt_trichotomy a.x.l z.x.l with ll | ee | gg
      · exact (no z hz ll sm large).elim
      · exact Or.inl (f.tie hz ha ee.symm)
      · exact Or.inr ⟨hz,large,gg⟩
    · rintro (rfl|⟨hb,hl,ls⟩)
      · exact ⟨ha,la,l⟩
      · exact ⟨hb,hl,ls.trans l⟩
  have an : a ∉ U := fun e => lt_irrefl _ (mem_filter.mp e).2.2
  unfold rank
  rw [eq,card_insert_of_notMem an]

def part (B P : Finset Rect) (i : Fin 3) : Finset Rect :=
  B.filter fun a => (if Large P a then 1 + rank B P a % 2 else 0) = i.val

lemma part_sub (B P : Finset Rect) (i : Fin 3) : part B P i ⊆ B :=
  filter_subset _ _

lemma part_covers (ha : a ∈ B) (P : Finset Rect) : ∃ i, a ∈ part B P i := by
  let n := if Large P a then 1 + rank B P a % 2 else 0
  have h : n < 3 := by unfold n; split <;> omega
  exact ⟨⟨n,h⟩,mem_filter.mpr ⟨ha,rfl⟩⟩

theorem parts_star (f : Flat B) (g : Flat P) (i : Fin 3) :
    AtMostOne (part B P i) P ∨ AtMostOne P (part B P i) := by
  by_cases zi : i.val = 0
  · left
    intro a ha p hp q hq ap aq
    by_contra neq
    have al : Large P a := ⟨p,hp,q,hq,ap,aq,neq⟩
    have e := (mem_filter.mp ha).2
    rw [ite_eq_left al] at e
    omega
  right
  intro p hp a ha d hd ap dp
  have fact : ∀ z ∈ part B P i, Large P z ∧ 1 + rank B P z % 2 = i.val := by
    intro z hz
    have zz := (mem_filter.mp hz).2
    split at zz
    · exact ⟨by assumption,zz⟩
    · exact False.elim (zi zz.symm)
  obtain ⟨la,ya⟩ := fact a ha
  obtain ⟨ld,yd⟩ := fact d hd
  have aa := part_sub B P i ha
  have dd := part_sub B P i hd
  rcases lt_trichotomy a.x.l d.x.l with l|e|l
  · have := rank_adjacent f g hp aa dd l la ap dp
    omega
  · exact f.tie aa dd e
  · have := rank_adjacent f g hp dd aa l ld dp ap
    omega

/-- A center and all its neighbors make up an entire component. -/
structure Hub (B P : Finset Rect) (u : Rect) : Prop where
  mem : u ∈ B ∪ P
  closed : ∀ z ∈ B ∪ P, ∀ w ∈ B ∪ P,
      u.x.Meets z.x → z.x.Meets w.x → u.x.Meets w.x
  complete : ∀ b ∈ B, ∀ p ∈ P, u.x.Meets b.x → u.x.Meets p.x → b.x.Meets p.x

lemma Hub.swap {u : Rect} (h : Hub B P u) : Hub P B u := by
  have e : P ∪ B = B ∪ P := union_comm P B
  refine ⟨e.symm ▸ h.mem,?_,fun b hb p hp ub up => (h.complete p hp b hb up ub).swap⟩
  rw [e]
  exact h.closed

lemma make_hub (f : Flat B) (g : Flat P) (h : AtMostOne B P) (hp : p ∈ P) :
    Hub B P p := by
  refine ⟨mem_union_right _ hp, ?_, ?_⟩
  · intro z hz w hw pz zw
    rcases mem_union.mp hz with zb | zp
    · rcases mem_union.mp hw with wb|wp
      · rw [←f.eq zb wb zw]
        exact pz
      · rw [←h z zb p hp w wp pz.swap zw]
        exact (Iv.Inside.refl _).meets
    · rw [g.eq hp zp pz]
      exact zw
  · intro b hb q hq pb pq
    rw [←g.eq hp hq pq]
    exact pb.swap

lemma hub_for (f : Flat B) (g : Flat P) (h : AtMostOne B P ∨ AtMostOne P B) (ha : a ∈ B) :
    ∃ u, Hub B P u ∧ u.x.Meets a.x := by
  rcases h with l|r
  · by_cases hit : ∃ p ∈ P, a.x.Meets p.x
    · obtain ⟨p,hp,ap⟩ := hit
      exact ⟨p, make_hub f g l hp, ap.swap⟩
    · refine ⟨a,⟨mem_union_left _ ha,?_,?_⟩,(Iv.Inside.refl _).meets⟩
      · intro z hz w _ az zw
        rcases mem_union.mp hz with zb|zp
        · rw [f.eq ha zb az]
          exact zw
        · exact (hit ⟨z,zp,az⟩).elim
      · exact fun _ _ p hp _ ap => (hit ⟨p,hp,ap⟩).elim
  · exact ⟨a,(make_hub g f r ha).swap,(Iv.Inside.refl _).meets⟩

end Guillotine
