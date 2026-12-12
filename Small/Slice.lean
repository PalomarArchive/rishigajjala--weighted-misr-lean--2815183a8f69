module

public import Small.Grid

@[expose] public section

/-!
# Guillotine cuts for the protected packing

Choose a member of maximum vertical rank. Its vertical span contains
every overlapping span. If all spans overlap it, no other member
can overlap its horizontal span.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short

def Fits (t : Window) (R : Box) :=
  ∀ a, (t a).1 ≤ (along a R).lo ∧ (along a R).hi ≤ (t a).2

def Below (c : Cut) (R : Box) := (along c.1 R).hi ≤ c.2
def Above (c : Cut) (R : Box) := c.2 ≤ (along c.1 R).lo

def low (t : Window) (c : Cut) : Window := fun a =>
  if a = c.1 then ((t a).1,min (t a).2 c.2) else t a

def high (t : Window) (c : Cut) : Window := fun a =>
  if a = c.1 then (max (t a).1 c.2,(t a).2) else t a

variable {B : Problem} {D : PackingGrid.Plane} {U I J : Ids} {G : Grid}
  {rank : Span → ℕ} {t : Window} {c : Cut} {R : Box}

theorem low_grid (h : t ∈ windows G) (g : c ∈ cuts G) : low t c ∈ windows G := by
  apply mem_windows.mpr
  intro a
  obtain ⟨x,y⟩ := mem_windows.mp h a
  by_cases e : a = c.1
  · rw [low,ite_eq_left e]
    refine ⟨x,?_⟩
    change min _ _ ∈ G a
    rcases min_choice (t a).2 c.2 with eq | eq <;> rw [eq]
    · exact y
    exact e.symm ▸ mem_cuts.mp g
  rw [low,ite_eq_right e]
  exact ⟨x,y⟩

theorem high_grid (h : t ∈ windows G) (g : c ∈ cuts G) : high t c ∈ windows G := by
  apply mem_windows.mpr
  intro a
  obtain ⟨x,y⟩ := mem_windows.mp h a
  by_cases e : a = c.1
  · rw [high,ite_eq_left e]
    refine ⟨?_,y⟩
    change max _ _ ∈ G a
    rcases max_choice (t a).1 c.2 with eq | eq <;> rw [eq]
    · exact x
    exact e.symm ▸ mem_cuts.mp g
  rw [high,ite_eq_right e]
  exact ⟨x,y⟩

theorem fits_low : Fits (low t c) R ↔ Fits t R ∧ Below c R := by
  constructor
  · intro h
    refine ⟨fun a => ?_,?_⟩
    · have f := h a
      by_cases e : a = c.1
      · rw [low,ite_eq_left e] at f
        exact ⟨f.1,f.2.trans (min_le_left _ _)⟩
      rwa [low,ite_eq_right e] at f
    have f := h c.1
    rw [low,ite_eq_left rfl] at f
    exact f.2.trans (min_le_right _ _)
  rintro ⟨h,l⟩ a
  by_cases e : a = c.1
  · subst a
    rw [low,ite_eq_left rfl]
    exact ⟨(h _).1,le_min (h _).2 l⟩
  rw [low,ite_eq_right e]
  exact h a

theorem fits_high : Fits (high t c) R ↔ Fits t R ∧ Above c R := by
  constructor
  · intro h
    refine ⟨fun a => ?_,?_⟩
    · have f := h a
      by_cases e : a = c.1
      · rw [high,ite_eq_left e] at f
        exact ⟨(le_max_left _ _).trans f.1,f.2⟩
      rwa [high,ite_eq_right e] at f
    have f := h c.1
    rw [high,ite_eq_left rfl] at f
    exact (le_max_right _ _).trans f.1
  rintro ⟨h,l⟩ a
  by_cases e : a = c.1
  · subst a
    rw [high,ite_eq_left rfl]
    exact ⟨max_le (h _).1 l,(h _).2⟩
  rw [high,ite_eq_right e]
  exact h a

theorem sides_apart (l : ∀ i ∈ I, Below c (B.rect i)) (r : ∀ i ∈ J, Above c (B.rect i)) :
    Separate B I J := by
  intro i hi j hj e
  have o : Overlap (along c.1 (B.rect i)) (along c.1 (B.rect j)) := by
    cases c.1
    · exact xOverlap e
    exact yOverlap e
  obtain ⟨x,a,b⟩ := o
  exact (b.1.trans a.2).not_ge ((l i hi).trans (r j hj))

structure Divides (B : Problem) (I : Ids) (c : Cut) : Prop where
  left : ∃ i ∈ I, Below c (B.rect i)
  right : ∃ i ∈ I, Above c (B.rect i)
  all : ∀ i ∈ I, Below c (B.rect i) ∨ Above c (B.rect i)

private theorem slice (g : On B G I) (a : Bool) (i : ℕ) (hi : i ∈ I)
    (inside : ∀ j ∈ I, Overlap (along a (B.rect j)) (along a (B.rect i)) →
      (along a (B.rect j)).within (along a (B.rect i)))
    (outside : ∃ j ∈ I, ¬ Overlap (along a (B.rect j)) (along a (B.rect i))) :
    ∃ c ∈ cuts G, Divides B I c := by
  let T := along a (B.rect i)
  have ends : Ends (G a) T := mem_windows.mp (g i hi) a
  have far : ∀ j ∈ I, (along a (B.rect j)).within T ∨
      (along a (B.rect j)).hi ≤ T.lo ∨ T.hi ≤ (along a (B.rect j)).lo := by
    intro j hj
    by_cases e : Overlap (along a (B.rect j)) T
    · exact .inl (inside j hj e)
    exact .inr (before_or_after e)
  obtain ⟨j,hj,dj⟩ := outside
  rcases before_or_after dj with h | h
  · refine ⟨(a,T.lo),mem_cuts.mpr ends.1,⟨j,hj,h⟩,⟨i,hi,le_rfl⟩,?_⟩
    intro k hk
    rcases far k hk with r | r | r
    · exact .inr r.1
    · exact .inl r
    exact .inr (T.proper.le.trans r)
  refine ⟨(a,T.hi),mem_cuts.mpr ends.2,⟨i,hi,le_rfl⟩,⟨j,hj,h⟩,?_⟩
  intro k hk
  rcases far k hk with r | r | r
  · exact .inl r.2
  · exact .inl (r.trans T.proper.le)
  exact .inr r

theorem guillotine (b : Valid B D U rank) (s : I ⊆ U ∩ B.prot)
    (g : On B G I) (p : Pack B I) (many : 1 < I.card) :
    ∃ c ∈ cuts G, Divides B I c := by
  obtain ⟨i,hi,top⟩ := exists_max_image I (fun k => rank (B.rect k).Y)
    (card_pos.mp (by omega))
  by_cases touch : ∀ j ∈ I, Overlap (B.rect j).Y (B.rect i).Y
  · have eq : ∀ j ∈ I, Overlap (B.rect j).X (B.rect i).X → j = i :=
      fun j hj x => p j hj i hi (meet_of_overlap x (touch j hj))
    apply slice g false i hi
    · intro j hj ov
      rw [eq j hj ov]
      exact srefl _
    obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp many
    by_cases ji : j = i
    · exact ⟨k,hk,fun ov => ne (ji.trans (eq k hk ov).symm)⟩
    exact ⟨j,hj,fun ov => ji (eq _ hj ov)⟩
  push Not at touch
  refine slice g true i hi ?_ touch
  intro j hj ov
  have mi := mem_image_of_mem B.rect (s hi)
  have mj := mem_image_of_mem B.rect (s hj)
  rcases b.bands.nested _ mj _ mi ov with h | h
  · exact h
  by_cases e : (B.rect i).Y = (B.rect j).Y
  · change (B.rect j).Y.within (B.rect i).Y
    rw [e]
    exact srefl _
  exact ((b.bands.strict _ mi _ mj h e).not_ge (top j hj)).elim

theorem Divides.parts (d : Divides B I c) :
    ∃ L H : Ids, L ∪ H = I ∧ L.card < I.card ∧ H.card < I.card ∧
      (∀ i ∈ L, Below c (B.rect i)) ∧ (∀ i ∈ H, Above c (B.rect i)) := by
  let L := I.filter fun i => Below c (B.rect i)
  let H := I.filter fun i => Above c (B.rect i)
  have l : ∀ i ∈ L, Below c (B.rect i) := fun _ h => (mem_filter.mp h).2
  have r : ∀ i ∈ H, Above c (B.rect i) := fun _ h => (mem_filter.mp h).2
  have sep := disjoint_left.mp (sides_apart l r).disjoint
  refine ⟨L,H,?_,?_,?_,l,r⟩
  · refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro i hi
    rcases d.all i hi with a | a
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  · obtain ⟨i,hi,h⟩ := d.right
    exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨i,hi,fun a => sep a (mem_filter.mpr ⟨hi,h⟩)⟩)
  obtain ⟨i,hi,h⟩ := d.left
  exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨i,hi,sep (mem_filter.mpr ⟨hi,h⟩)⟩)

end Short
