module

public import Guillotine.OrdinaryCuts

@[expose] public section

/-!
An obstruction cannot cross an inherited black coordinate. Thus it lives
in one strip. A wall obstruction is ruled out by its extremal height. In
the remaining strips a crossing of the preliminary red median is charged
before any search step. If no such crossing occurs, the common median
search step is visible from every endpoint inside the obstruction.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
namespace Ordinary

variable {A C S : Finset Rect} {W q : Rect} {B R J : Finset ℝ}
    {P : ℝ → Finset ℝ} {F : Rect → Finset Rect} {b : ℕ} {p : ℝ}

lemma witness_free (u : Witness A C F S W) (w : Stored C F)
    (black : ∀ a ∈ A, Avoid a.x B)
    (clean : ∀ q ∈ C, ∀ a ∈ F q, Avoid a.x (vertical b A B R J P q)) :
    Avoid W.x B := by
  intro x xb hx
  obtain ⟨a,hs,hit⟩ := u.x.cover _ hx
  rcases mem_union.mp (u.sub hs) with row|child
  · exact black _ row x xb hit
  obtain ⟨q,hq,f⟩ := mem_biUnion.mp child
  exact clean q hq a f x (black_sub (mem_filter.mpr
    ⟨xb,hit.up (w q hq a f).1⟩)) hit

/-- A split needed by a particular obstruction is either the one red
median in its strip or a common step of the search on row sides. -/
lemma separator (u : Witness A C F S W) (v : Local A C) (w : Stored C F)
    (free : Avoid W.x B) (m : Medians B R J) (s : Search (sides A) P)
    (keep : ∀ a ∈ A, Avoid a.x J) :
    ∃ p, W.x.Hit p ∧ (∀ a ∈ A, ¬a.x.Hit p) ∧
      (∀ z, W.x.Hit z → p ∈ P z ∪ J) ∧ (∀ z ∈ J, W.x.Hit z → z = p) := by
  by_cases k : ∃ x ∈ J, W.x.Hit x
  · obtain ⟨x,xj,hx⟩ := k
    exact ⟨x,hx,fun a ha => keep a ha x xj,fun _ _ => mem_union_right _ xj,
      fun z zj hz => m.unique z zj x xj (avoid_same free hz hx)⟩
  obtain ⟨x,hx,hp,all⟩ := s.common W.x (u.needs_side v w)
  exact ⟨x,hp,fun _ ha => v.sides_clean hx ha,
    fun _ hz => mem_union_left _ (all _ hz),fun z zj hz => (k ⟨z,zj,hz⟩).elim⟩

lemma along_mem {α : Type*} [LinearOrder α] {B R J : Finset α}
    {P : α → Finset α} {l r x : α} (h : x ∈ P l ∪ J)
    (lx : l < x) (xr : x < r) (eq : Same B l x) (nn : ¬First b B R l)
    (block : ∀ z ∈ J, l < z → z < x → False) : x ∈ along b B R J P l r :=
  mem_filter.mpr ⟨h,lx,xr,eq,nn,block⟩

/-- An obstruction with no applicable wall rule charges the split to
a child endpoint on the same side of the preliminary median. -/
lemma forced (free : Avoid W.x B)
    (front : ∀ z, W.x.Hit z → ¬First b B R z)
    (back : ∀ z, W.x.Hit z → ¬First (α := ℝᵒᵈ) b B R z)
    (pw : W.x.Hit p) (use : ∀ z, W.x.Hit z → p ∈ P z ∪ J)
    (only : ∀ z ∈ J, W.x.Hit z → z = p)
    (qp : q.x.Hit p) (endpt : W.x.Hit q.x.l ∨ W.x.Hit q.x.r) :
    p ∈ vertical b A B R J P q := by
  have g : ¬ wallChild b B R q := by
    rintro (e | e)
    · exact front p pw (e.down qp.2.le)
    · exact back p pw (e.1.down qp.1.le)
  rw [vertical,ite_eq_right g]
  rcases endpt with l|r
  · refine mem_union_left _ (mem_union_right _ (along_mem (use _ l)
      qp.1 qp.2 (avoid_same free l pw) (front _ l) ?_))
    intro z hz lz zp
    exact zp.ne (only z hz ⟨l.1.trans lz,zp.trans pw.2⟩)
  · refine mem_union_right _ (along_mem (α := ℝᵒᵈ) (use _ r) qp.2 qp.1
      (avoid_same free r pw).reverse (back _ r) ?_)
    intro z hz zr pz
    have e : (z : ℝ) = p := only z hz ⟨pw.1.trans pz,lt_trans zr r.2⟩
    exact (ne_of_lt (α := ℝ) pz) e.symm

lemma plan (v : Local A C) (black : ∀ a ∈ A, Avoid a.x B)
    (keep : ∀ a ∈ A, Avoid a.x J) (m : Medians B R J) (s : Search (sides A) P)
    (b : ℕ) {t : ℝ} (row : ∀ a ∈ A, a.y.Hit t) :
    Plan A C (vertical b A B R J P) (horizontal b A C B R t) := by
  intro F w sep clean
  by_contra fail
  obtain ⟨S,W,u⟩ := getWitness v w sep fail
  have free : Avoid W.x B :=
    witness_free u w black (fun q hq a ha => (clean q hq a ha).1)
  have front : ∀ z, W.x.Hit z → ¬First b B R z := by
    intro z hz d
    refine wall_impossible u v w clean row true _ (mirror_up b B R) ?_
      (right_pay b A C B R J P t)
    intro x hx
    exact d.move (avoid_same free hz (view_hit.mp hx))
  have back : ∀ z, W.x.Hit z → ¬First (α := ℝᵒᵈ) b B R z := by
    intro z hz d
    refine wall_impossible u v w clean row false _ (last_up b B R) ?_
      (left_pay b A C B R J P t)
    intro x hx
    exact ⟨d.move (avoid_same free hz hx).reverse,front x hx⟩
  obtain ⟨p,pw,miss,use,only⟩ := separator u v w free m s keep
  obtain ⟨a,hs,ap⟩ := u.x.cover _ pw
  rcases mem_union.mp (u.sub hs) with ha|hf
  · exact miss a ha ap
  obtain ⟨q,hq,f⟩ := mem_biUnion.mp hf
  exact (clean q hq a f).1 p (forced free front back pw use only
    (ap.up (w q hq a f).1) (u.endpoint v w hq f hs)) ap

end Ordinary

open Ordinary in
theorem ordinaryPlans : OrdinaryTheorem := by
  intro k A C B R v small dj safe few black
  obtain ⟨J,m,count⟩ := make_medians dj
  let U := A.filter fun a => Avoid a.x J
  have sub : U ⊆ A := filter_subset _ _
  have loc := v.sub sub
  obtain ⟨t,row⟩ := loc.row
  obtain ⟨P,s⟩ := search_exists (sides U)
  refine ⟨U,vertical (width k) U B R J P,horizontal (width k) U C B R t,sub,
    (row_loss v J).trans count,?_,?_⟩
  · exact plan loc (fun a ha => black a (sub ha)) (fun _ ha => (mem_filter.mp ha).2)
      m s (width k) row
  · exact fun _ _ => next_cuts ((card_le_card sub).trans small) dj safe few m s

end Guillotine
