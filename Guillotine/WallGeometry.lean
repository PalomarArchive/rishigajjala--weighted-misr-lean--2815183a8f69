module

public import Guillotine.Interface

@[expose] public section

/-!
A single proof treats both walls by optionally reflecting the x-axis.
View the protected wall as the left wall. An upward-closed predicate on
x-coordinates specifies the part of the row being treated this way. A
child whose left endpoint belongs to that part may receive cuts. All
other children reaching into that part start to the left of it.
-/
noncomputable section
namespace Guillotine.Ordinary
open Finset
open scoped Classical

/-- The x-coordinate in the chosen view. -/
def point (rev : Bool) (x : ℝ) := if rev then -x else x

def view (rev : Bool) (a : Rect) : Iv :=
  if rev then ⟨-a.x.r,-a.x.l,neg_lt_neg a.x.pos⟩ else a.x

variable {A C S : Finset Rect} {a d q W : Rect} {rev : Bool} {x t : ℝ}

lemma view_hit : (view rev a).Hit x ↔ a.x.Hit (point rev x) := by
  cases rev
  · exact Iff.rfl
  · change -a.x.r < x ∧ x < -a.x.l ↔ a.x.l < -x ∧ -x < a.x.r
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

lemma view_meets : (view rev a).Meets (view rev d) ↔ a.x.Meets d.x := by
  cases rev <;> simp [Iv.Meets,view,and_comm]

lemma view_inside : (view rev a).Inside (view rev d) ↔ a.x.Inside d.x := by
  cases rev <;> simp [Iv.Inside,view,and_comm]

lemma view_away : (view rev a).Away (view rev d) ↔ a.x.Away d.x := by
  cases rev <;> simp [Iv.Away,view,or_comm]

lemma left_mem (rev : Bool) (ha : a ∈ A) : point rev (view rev a).l ∈ sides A := by
  cases rev
  · exact mem_union_left _ (mem_image_of_mem _ ha)
  · simpa [point,view] using
      (show a.x.r ∈ sides A from mem_union_right _ (mem_image_of_mem _ ha))

lemma right_mem (rev : Bool) (ha : a ∈ A) : point rev (view rev a).r ∈ sides A := by
  cases rev
  · exact mem_union_right _ (mem_image_of_mem _ ha)
  · simpa [point,view] using
      (show a.x.l ∈ sides A from mem_union_left _ (mem_image_of_mem _ ha))

/-- For a sweep from right to left, the left coordinate of the last row
member that starts strictly before the current right boundary. -/
def starts (rev : Bool) (A : Finset Rect) (r : ℝ) : Finset ℝ :=
  (A.image fun a => (view rev a).l).filter (· < r)

def pivot (rev : Bool) (A : Finset Rect) (r : ℝ) : ℝ :=
  if h : (starts rev A r).Nonempty then (starts rev A r).max' h else 0

lemma pivot_mem {r : ℝ} (h : (starts rev A r).Nonempty) :
    pivot rev A r ∈ starts rev A r := by
  rw [pivot,dite_eq_left h]
  exact max'_mem _ h

lemma le_pivot {r x : ℝ} (h : x ∈ starts rev A r) : x ≤ pivot rev A r := by
  rw [pivot,dite_eq_left (show (starts rev A r).Nonempty from ⟨x,h⟩)]
  exact le_max' _ _ h

lemma pivot_stable {r x : ℝ} (h : (starts rev A r).Nonempty)
    (lo : pivot rev A r < x) (hi : x < r) : pivot rev A x = pivot rev A r := by
  have k : pivot rev A r ∈ starts rev A x :=
    mem_filter.mpr ⟨(mem_filter.mp (pivot_mem h)).1,lo⟩
  have px := pivot_mem (show (starts rev A x).Nonempty from ⟨_,k⟩)
  obtain ⟨m,l⟩ := mem_filter.mp px
  exact le_antisymm (le_pivot (mem_filter.mpr ⟨m,l.trans hi⟩)) (le_pivot k)

lemma active_start {F : Rect → Finset Rect} (u : Witness A C F S W)
    (rev : Bool) (ha : a ∈ A) (hs : a ∈ S) :
    (view rev a).l ∈ starts rev A (view rev W).r :=
  mem_filter.mpr ⟨mem_image_of_mem _ ha,
    (view rev a).pos.trans_le (view_inside.mpr (u.x.within _ hs)).2⟩

/-- Use *all* saved row members when defining the pivot, even if some
are absent from the obstructing set. This makes the cut recoverable at
the left endpoint of each child that it could enter. -/
lemma exposed_side {F : Rect → Finset Rect} (u : Witness A C F S W)
    (v : Local A C) (w : Stored C F) (rev : Bool) :
    ∃ p, (view rev W).Hit p ∧ pivot rev A (view rev W).r ≤ p ∧
      point rev p ∈ sides A := by
  obtain ⟨a,ha,hs⟩ := u.active
  have st := active_start u rev ha hs
  let L := pivot rev A (view rev W).r
  rcases lt_or_ge (view rev W).l L with h|h
  · obtain ⟨m,l⟩ := mem_filter.mp (pivot_mem (show (starts rev A (view rev W).r).Nonempty
      from ⟨_,st⟩))
    obtain ⟨q,hq,e⟩ := mem_image.mp m
    exact ⟨L,⟨h,l⟩,le_rfl,by rw [show L = _ from e.symm]; exact left_mem rev hq⟩
  · have inside : (view rev a).Inside (view rev W) := view_inside.mpr (u.x.within _ hs)
    have narrow : ¬ (view rev W).Inside (view rev a) :=
      fun e => u.row_narrow v w ha hs (view_inside.mp e)
    rcases inside.meets.endpoint narrow with l|r
    · exact (l.1.not_ge ((le_pivot st).trans h)).elim
    · exact ⟨_,r,h.trans r.1.le,right_mem rev ha⟩

/-- Two candidate cut heights, the deepest protected bottom above the
row and the highest protected top below. Defaults for empty sides are
harmless since the bound is on the size of the entire set. -/
def upper (P : Finset Rect) (t : ℝ) : Finset ℝ :=
  (P.image fun q => q.y.l).filter (t < ·)
def lower (P : Finset Rect) (t : ℝ) : Finset ℝ :=
  (P.image fun q => q.y.r).filter (· < t)
def heights (P : Finset Rect) (t : ℝ) : Finset ℝ :=
  {if h : (upper P t).Nonempty then (upper P t).min' h else t,
   if h : (lower P t).Nonempty then (lower P t).max' h else t}

lemma heights_card (P : Finset Rect) (t : ℝ) : (heights P t).card ≤ 2 := by
  unfold heights
  exact (card_insert_le _ _).trans (by simp)

lemma height_above {P : Finset Rect} (hq : q ∈ P) (h : t < q.y.l) :
    ∃ d ∈ P, d.y.l ∈ heights P t ∧ t < d.y.l ∧ d.y.l ≤ q.y.l := by
  have e : q.y.l ∈ upper P t := mem_filter.mpr ⟨mem_image_of_mem _ hq,h⟩
  have n : (upper P t).Nonempty := ⟨_,e⟩
  obtain ⟨m,k⟩ := mem_filter.mp (min'_mem _ n)
  obtain ⟨d,hd,eq⟩ := mem_image.mp m
  refine ⟨d,hd,?_⟩
  rw [eq,heights,dite_eq_left n]
  exact ⟨mem_insert_self _ _,k,min'_le _ _ e⟩

lemma height_below {P : Finset Rect} (hq : q ∈ P) (h : q.y.r < t) :
    ∃ d ∈ P, d.y.r ∈ heights P t ∧ q.y.r ≤ d.y.r ∧ d.y.r < t := by
  have e : q.y.r ∈ lower P t := mem_filter.mpr ⟨mem_image_of_mem _ hq,h⟩
  have n : (lower P t).Nonempty := ⟨_,e⟩
  obtain ⟨m,k⟩ := mem_filter.mp (max'_mem _ n)
  obtain ⟨d,hd,eq⟩ := mem_image.mp m
  refine ⟨d,hd,?_⟩
  rw [eq,heights,dite_eq_left n]
  exact ⟨mem_insert_of_mem (mem_singleton_self _),le_max' _ _ e,k⟩

lemma hit_boundary {I J : Iv} (h : I.Hit x) (e : x = J.l ∨ x = J.r) :
    I.Meets J := by
  rcases e with rfl|rfl
  · exact ⟨h.1.trans J.pos,h.2⟩
  · exact ⟨h.1,J.pos.trans h.2⟩


lemma cross_height {P : Finset Rect} {F : Rect → Finset Rect}
    (u : Witness A C F S W) (row : ∀ a ∈ A, a.y.Hit t)
    (hq : q ∈ P) (s : a ∈ S) (w : a.Within q)
    (miss : ∀ b ∈ A, b ∈ S → b.y.Away q.y) :
    ∃ y ∈ heights P t, W.y.Hit y ∧ ∃ d ∈ P, y = d.y.l ∨ y = d.y.r := by
  obtain ⟨b,hb,bs⟩ := u.active
  have wh := (row b hb).up (u.y.within _ bs)
  have aw := u.y.within _ s
  rcases miss b hb bs with lo|hi
  · obtain ⟨d,hd,g,l,r⟩ := height_above hq ((row b hb).2.trans_le lo)
    exact ⟨_,g,⟨wh.1.trans l,((r.trans w.2.1).trans_lt a.y.pos).trans_le aw.2⟩,
      d,hd,Or.inl rfl⟩
  · obtain ⟨d,hd,g,l,r⟩ := height_below hq (hi.trans_lt (row b hb).1)
    exact ⟨_,g,⟨(aw.1.trans_lt a.y.pos).trans_le (w.2.2.trans l),r.trans wh.2⟩,
      d,hd,Or.inr rfl⟩

/-- Protected children still reaching strictly past a sweep coordinate. -/
def reaches (rev : Bool) (allow : ℝ → Prop) (C : Finset Rect) (x : ℝ) : Finset Rect :=
  C.filter fun q => ¬allow (view rev q).l ∧ x < (view rev q).r

def wallY (rev : Bool) (allow : ℝ → Prop) (A C : Finset Rect) (t : ℝ) (q : Rect) :
    Finset ℝ :=
  heights (reaches rev allow C (pivot rev A (view rev q).l)) t

lemma lower_bound {I : Iv} {p : ℝ → Prop} {y : ℝ}
    (mono : ∀ x z, x ≤ z → p x → p z)
    (all : ∀ x, I.Hit x → p x) (n : ¬p y) : y ≤ I.l := by
  by_contra! k
  obtain ⟨z,l,r⟩ := exists_between (lt_min k I.pos)
  exact n (mono z y (lt_min_iff.mp r).1.le (all z ⟨l,(lt_min_iff.mp r).2⟩))

/-- An obstruction wholly in the wall region cannot survive. A protected
child reaching beyond the pivot forces a horizontal separation. Any child
entered by this separator starts between the pivot and the right edge of
the obstruction, and so computes exactly the same pair of heights. -/
theorem wall_impossible {F : Rect → Finset Rect} {X Y : Cuts}
    (u : Witness A C F S W) (v : Local A C) (w : Stored C F)
    (clean : ∀ q ∈ C, ∀ a ∈ F q, Avoid a.x (X q) ∧ Avoid a.y (Y q))
    (row : ∀ a ∈ A, a.y.Hit t) (rev : Bool) (allow : ℝ → Prop)
    (up : ∀ x z, x ≤ z → allow x → allow z)
    (all : ∀ x, (view rev W).Hit x → allow x)
    (pay : ∀ q ∈ C, allow (view rev q).l →
      sides A ⊆ X q ∧ wallY rev allow A C t q ⊆ Y q) : False := by
  let I := view rev W
  let L := pivot rev A I.r
  let P := reaches rev allow C L
  obtain ⟨b,hb,bs⟩ := u.active
  have start := active_start u rev hb bs
  have n : (starts rev A I.r).Nonempty := ⟨_,start⟩
  have wl : I.l ≤ L :=
    (view_inside.mpr (u.x.within _ bs)).1.trans (le_pivot start)
  have left : ∀ d ∈ P, (view rev d).l ≤ I.l :=
    fun _ hd => lower_bound up all (mem_filter.mp hd).2.1
  have miss : ∀ d ∈ P, ∀ a ∈ A, a ∈ S → a.y.Away d.y := by
    intro d hd a ha hs
    have ax : (view rev a).Inside I := view_inside.mpr (u.x.within _ hs)
    have l : (view rev a).l ≤ L := le_pivot (active_start u rev ha hs)
    have r : L < (view rev d).r := (mem_filter.mp hd).2.2
    exact (v.miss a ha d (mem_filter.mp hd).1).y (view_meets.mp
      ⟨l.trans_lt r,((left d hd).trans ax.1).trans_lt (view rev a).pos⟩)
  -- The exposed side cannot be crossed by another row member.
  obtain ⟨p,pw,lp,side⟩ := exposed_side u v w rev
  obtain ⟨a,hs,ap⟩ := u.x.cover _ (view_hit.mp pw)
  rcases mem_union.mp (u.sub hs) with ha|ha
  · exact v.sides_clean side ha ap
  obtain ⟨q,hq,f⟩ := mem_biUnion.mp ha
  have aq := w _ hq _ f
  have pr := ((view_hit.mpr ap).up (show (view rev a).Inside (view rev q) from
    view_inside.mpr aq.1)).2
  have prot : q ∈ P := by
    refine mem_filter.mpr ⟨hq,?_,lp.trans_lt pr⟩
    exact fun g => (clean q hq a f).1 _ ((pay q hq g).1 side) ap
  -- At the extremal height the crossing child must lie farther right.
  obtain ⟨y,hy,wy,d,hd,edge⟩ := cross_height u row prot hs aq (miss q prot)
  obtain ⟨z,zs,zy⟩ := u.y.cover _ wy
  have meet := hit_boundary zy edge
  rcases mem_union.mp (u.sub zs) with hz|hz
  · exact meet.near (miss d hd z hz zs)
  obtain ⟨e,he,ef⟩ := mem_biUnion.mp hz
  have ze := w _ he _ ef
  have ey := zy.up ze.2
  have ne : e ≠ d := by
    intro g
    subst e
    rcases edge with rfl|rfl
    · exact lt_irrefl _ ey.1
    · exact lt_irrefl _ ey.2
  have away : (view rev e).Away (view rev d) :=
    view_away.mpr ((v.sep.packing _ he _ (mem_filter.mp hd).1 ne).x
      (hit_boundary ey edge))
  have ez : (view rev e).Meets I :=
    ((show (view rev z).Inside I from view_inside.mpr (u.x.within _ zs)).meets.swap.up
      (view_inside.mpr ze.1)).swap
  have le : L < (view rev e).l := (show L < (view rev d).r from
    (mem_filter.mp hd).2.2).trans_le (away.resolve_left
      (not_le.mpr ((left d hd).trans_lt ez.2)))
  have auth := (pay e he (all _ ⟨wl.trans_lt le,ez.1⟩)).2
  unfold wallY at auth
  rw [pivot_stable n le ez.1] at auth
  exact (clean _ he _ ef).2 y (auth hy) zy

end Guillotine.Ordinary
