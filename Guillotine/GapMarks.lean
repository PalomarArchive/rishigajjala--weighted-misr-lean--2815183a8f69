module

public import Guillotine.Interface

@[expose] public section

/-!
Black marks delimit open strips. We only need to compare strip positions,
so no auxiliary bounding rectangle is required. A set of preliminary medians
picks exactly one red coordinate in every nonempty strip. Everything about
endpoint charges works on an arbitrary linear order, including its dual.
-/
noncomputable section
namespace Guillotine.Ordinary
open Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {B R J : Finset α} {x y z p : α} {b : ℕ}

/-- Two positions have the same strict comparisons to every black mark. -/
def Same (B : Finset α) (x y : α) : Prop :=
  ∀ p ∈ B, (x < p ↔ y < p) ∧ (p < x ↔ p < y)

lemma Same.refl (B : Finset α) (x : α) : Same B x x :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

lemma Same.symm (h : Same B x y) : Same B y x :=
  fun p hp => ⟨(h p hp).1.symm,(h p hp).2.symm⟩

lemma Same.trans (h : Same B x y) (g : Same B y z) : Same B x z :=
  fun p hp => ⟨(h p hp).1.trans (g p hp).1,(h p hp).2.trans (g p hp).2⟩

lemma Same.reverse (h : Same B x y) : Same (α := αᵒᵈ) B x y :=
  fun p hp => ⟨(h p hp).2,(h p hp).1⟩

lemma Same.lower (h : Same B x y) : B.filter (· < x) = B.filter (· < y) := by
  ext p
  simp only [mem_filter]
  exact and_congr_right fun hp => (h p hp).2

lemma same_of_count (hx : x ∉ B) (hy : y ∉ B)
    (eq : (B.filter (· < x)).card = (B.filter (· < y)).card) :
    Same B x y := by
  have filt : B.filter (· < x) = B.filter (· < y) := by
    rcases le_total x y with h|h
    · exact eq_of_subset_of_card_le (fun a ha => by
        obtain ⟨ha,ax⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨ha,ax.trans_le h⟩) eq.ge
    · exact (eq_of_subset_of_card_le (fun a ha => by
        obtain ⟨ha,ay⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨ha,ay.trans_le h⟩) eq.le).symm
  intro p hp
  have iff : p < x ↔ p < y := by
    simpa only [mem_filter,hp,true_and] using (show p ∈ B.filter (· < x) ↔
      p ∈ B.filter (· < y) by rw [filt])
  refine ⟨?_,iff⟩
  have ex : x ≠ p := fun e => hx (e ▸ hp)
  have ey : y ≠ p := fun e => hy (e ▸ hp)
  exact ⟨fun a => lt_of_le_of_ne (le_of_not_gt fun g => (iff.mpr g).not_ge a.le) ey,
    fun a => lt_of_le_of_ne (le_of_not_gt fun g => (iff.mp g).not_ge a.le) ex⟩

/-- The prefix of strips protecting the right wall. On the dual order
this predicate selects the suffix protecting the left wall. -/
def First (b : ℕ) (B R : Finset α) (x : α) : Prop :=
  (B.filter (· < x)).card < b ∧ ∀ r ∈ R, ∃ p ∈ B, x < p ∧ p < r

lemma First.down (h : First b B R y) (xy : x ≤ y) : First b B R x := by
  refine ⟨lt_of_le_of_lt (card_le_card ?_) h.1,?_⟩
  · intro a ha
    obtain ⟨aB,ax⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨aB,ax.trans_le xy⟩
  · intro r hr
    obtain ⟨p,hp,yp,pr⟩ := h.2 r hr
    exact ⟨p,hp,xy.trans_lt yp,pr⟩

lemma First.move (h : First b B R x) (xy : Same B x y) : First b B R y := by
  refine ⟨xy.lower ▸ h.1, ?_⟩
  intro r hr
  obtain ⟨p,hp,xp,pr⟩ := h.2 r hr
  exact ⟨p,hp,(xy p hp).1.mp xp,pr⟩

lemma First.few (h : First b B R y) (x : α) : (inside B x y).card < b := by
  refine lt_of_le_of_lt (card_le_card ?_) h.1
  intro a ha
  obtain ⟨aB,_,ay⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨aB,ay⟩

lemma First.empty (h : First b B R y) (x : α) : inside R x y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨rR,_,ry⟩ := mem_filter.mp hr
  obtain ⟨p,_,yp,pr⟩ := h.2 r rR
  exact ry.not_ge (yp.trans pr).le

def cell (B R : Finset α) (x : α) : Finset α := R.filter (Same B x)

lemma Same.cell_eq (h : Same B x y) (R : Finset α) : cell B R x = cell B R y := by
  ext z
  simp only [cell,mem_filter]
  exact and_congr_right fun _ => ⟨h.symm.trans,h.trans⟩

lemma cell_dual (B R : Finset α) (x : α) :
    cell (α := αᵒᵈ) B R x = cell B R x := by
  apply Finset.ext (α := α)
  intro z
  change z ∈ R.filter (fun a : α => Same (α := αᵒᵈ) B x a) ↔ z ∈ R.filter (Same B x)
  simp only [mem_filter]
  exact and_congr_right fun _ => ⟨fun e => Same.reverse (α := αᵒᵈ) e, fun e => e.reverse⟩

lemma cell_gap (hp : p ∈ B) (hz : z ∈ gap B R p) :
    cell B R z = gap B R p := by
  obtain ⟨_,zp,bt⟩ := mem_filter.mp hz
  ext y
  simp only [cell,gap,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨(h _ hp).1.mp zp,fun a ha ap => (h a ha).2.mp (bt a ha ap)⟩
  · rintro ⟨yp,by'⟩ a ha
    rcases lt_or_ge a p with ap|pa
    · have za := bt a ha ap
      have ya := by' a ha ap
      simp [za,ya,not_lt.mpr za.le,not_lt.mpr ya.le]
    · have za := zp.trans_le pa
      have ya := yp.trans_le pa
      simp [za,ya,not_lt.mpr za.le,not_lt.mpr ya.le]

structure Medians (B R J : Finset α) : Prop where
  unique : ∀ x ∈ J, ∀ y ∈ J, Same B x y → x = y
  pick : ∀ z ∈ R, ∃ x ∈ J, Median x (cell B R z)

lemma Medians.reverse (m : Medians B R J) : Medians (α := αᵒᵈ) B R J := by
  refine ⟨fun x hx y hy h => m.unique x hx y hy h.reverse,?_⟩
  intro z hz
  obtain ⟨x,hx,h,l,r⟩ := m.pick z hz
  refine ⟨x,hx,?_⟩
  rw [cell_dual B R z]
  exact ⟨h,r,l⟩

lemma Medians.gap (m : Medians B R J) (hp : p ∈ B) (hn : (gap B R p).Nonempty) :
    ∃ x ∈ J, Median x (gap B R p) := by
  obtain ⟨z,hz⟩ := hn
  rw [← cell_gap hp hz]
  exact m.pick z (mem_filter.mp hz).1

lemma make_medians {B R : Finset ℝ} (d : Disjoint B R) :
    ∃ J, Medians B R J ∧ J.card ≤ B.card + 1 := by
  let sel (V : Finset ℝ) := if h : V.Nonempty then (median_exists h).choose else 0
  let J := R.filter fun z => sel (cell B R z) = z
  have m : Medians B R J := by
    constructor
    · intro x hx y hy xy
      rw [← (mem_filter.mp hx).2, xy.cell_eq R]
      exact (mem_filter.mp hy).2
    · intro z hz
      have n : (cell B R z).Nonempty := ⟨z,mem_filter.mpr ⟨hz,Same.refl _ _⟩⟩
      have s : Median (sel (cell B R z)) (cell B R z) := by
        unfold sel
        rw [dite_eq_left n]
        exact (median_exists n).choose_spec
      refine ⟨_,mem_filter.mpr ⟨(mem_filter.mp s.1).1,?_⟩,s⟩
      rw [← (mem_filter.mp s.1).2.cell_eq R]
  refine ⟨J,m,?_⟩
  have no : ∀ x ∈ J, x ∉ B :=
    fun _ hx hb => disjoint_left.mp d hb (mem_filter.mp hx).1
  rw [← card_range (B.card+1)]
  apply card_le_card_of_injOn (fun x => (B.filter (· < x)).card)
  · exact fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  · exact fun x hx y hy eq => m.unique x hx y hy (same_of_count (no x hx) (no y hy) eq)


/-- A search path starts at an endpoint in an ordinary strip. Its initial
split at the designated red median blocks all charges strictly beyond it. -/
def along (b : ℕ) (B R J : Finset α) (P : α → Finset α) (l r : α) : Finset α :=
  (P l ∪ J).filter fun x => l < x ∧ x < r ∧ Same B l x ∧ ¬First b B R l ∧
    ∀ z ∈ J, l < z → z < x → False

variable {l r : α} {P : α → Finset α}
lemma Medians.along_card (m : Medians B R J) (b : ℕ) (P : α → Finset α) (l r : α) :
    (along b B R J P l r).card ≤ (P l).card + 1 := by
  have inj : (J.filter (Same B l)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨xj,lx⟩ := mem_filter.mp hx
    obtain ⟨yj,ly⟩ := mem_filter.mp hy
    exact m.unique x xj y yj (lx.symm.trans ly)
  have sub : along b B R J P l r ⊆ P l ∪ J.filter (Same B l) := by
    intro x hx
    obtain ⟨h,_,_,lx,_⟩ := mem_filter.mp hx
    exact mem_union.mpr ((mem_union.mp h).imp_right fun e => mem_filter.mpr ⟨e,lx⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left inj _))

lemma Medians.along_end (m : Medians B R J) (d : Disjoint B R)
    (b : ℕ) (P : α → Finset α) (l r : α) :
    StripEnd b B R (along b B R J P l r) l r := by
  constructor
  · intro x hx p hp
    obtain ⟨hp,lp,_⟩ := mem_filter.mp hp
    obtain ⟨_,_,_,lx,_⟩ := mem_filter.mp hx
    exact (lx p hp).1.mp lp
  · intro x hx p hp no
    obtain ⟨pb,lp,_⟩ := mem_filter.mp hp
    obtain ⟨_,_,_,_,nf,_⟩ := mem_filter.mp hx
    by_contra! few
    apply nf
    constructor
    · refine lt_of_le_of_lt (card_le_card ?_) few
      intro a ha
      obtain ⟨ab,al⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ab,al.trans lp⟩
    · intro z hz
      refine ⟨p,pb,lp,?_⟩
      rcases lt_trichotomy p z with a|a|a
      · exact a
      · exact (disjoint_left.mp d pb (a ▸ hz)).elim
      · exact ((card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,a⟩⟩).ne' no).elim
  · intro p hp _ n
    obtain ⟨z,zj,zm⟩ := m.gap (mem_filter.mp hp).1 n
    refine ⟨z,zm,?_⟩
    intro lz x hx
    obtain ⟨_,_,_,_,_,block⟩ := mem_filter.mp hx
    exact le_of_not_gt (block z zj lz)

lemma avoid_same {I : Iv} {B : Finset ℝ} {x z : ℝ} (free : Avoid I B)
    (hx : I.Hit x) (hz : I.Hit z) : Same B x z := by
  intro p hp
  rcases le_or_gt p I.l with h|h
  · have px := h.trans_lt hx.1
    have pz := h.trans_lt hz.1
    simp [px,pz,not_lt.mpr px.le,not_lt.mpr pz.le]
  · have v : I.r ≤ p := le_of_not_gt fun e => free p hp ⟨h,e⟩
    have xp := hx.2.trans_le v
    have zp := hz.2.trans_le v
    simp [xp,zp,not_lt.mpr xp.le,not_lt.mpr zp.le]

/-- The loss for preliminary median splits is at most one row member
per distinct median. -/
lemma row_loss {A C : Finset Rect} (v : Local A C) (J : Finset ℝ) :
    (A \ A.filter (fun a => Avoid a.x J)).card ≤ J.card := by
  let U := A.filter fun a => Avoid a.x J
  have cut : ∀ a ∈ A \ U, ∃ z ∈ J, a.x.Hit z := by
    intro a ha
    obtain ⟨h,n⟩ := mem_sdiff.mp ha
    by_contra! g
    exact n (mem_filter.mpr ⟨h,g⟩)
  choose! f good hit using cut
  apply card_le_card_of_injOn f
  · exact fun a ha => good a ha
  · intro a ha d hd e
    exact v.isFlat.eq (mem_sdiff.mp ha).1 (mem_sdiff.mp hd).1
      ((hit a ha).meets (e ▸ hit d hd))

end Guillotine.Ordinary
