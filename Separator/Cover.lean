module

public import Separator.Encode

@[expose] public section

/-!
# A finite closed cover

Every point of an open box in the board belongs to the closure of a
tile that meets the box. To see this, shrink around the point once for
each tile whose closure misses it, then use the density hypothesis on the
resulting open box. On a line, the colors of such a finite closed cover
are constant if they agree at shared points.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short.Tile

def Closed (I : Span) (x : ℝ) := I.lo ≤ x ∧ x ≤ I.hi
def AtPoint (Q : Box) (x y : ℝ) := Closed Q.X x ∧ Closed Q.Y y

variable {I J : Span} {T U Q A B : Box} {x y : ℝ}
  {F G : Finset Box}

theorem point_of_hit (h : T.hit x y) : AtPoint T x y :=
  ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩

theorem meet_at (h : T.hit x y) (a : AtPoint U x y) : T.meets U :=
  meet_of_overlap (overlap_of_bounds (h.1.1.trans_le a.1.2) (a.1.1.trans_lt h.1.2))
    (overlap_of_bounds (h.2.1.trans_le a.2.2) (a.2.1.trans_lt h.2.2))

theorem contact_at (h : AtPoint T x y) (a : AtPoint U x y) : Contact T U :=
  ⟨⟨h.1.1.trans a.1.2,a.1.1.trans h.1.2⟩,h.2.1.trans a.2.2,a.2.1.trans h.2.2⟩

private theorem narrow_span (h : I.hit x) (J : Span) :
    ∃ I' : Span, I'.within I ∧ I'.hit x ∧ (Overlap I' J → Closed J x) := by
  by_cases hl : x < J.lo
  · have lt := lt_min h.2 hl
    refine ⟨⟨I.lo,min I.hi J.lo,h.1.trans lt⟩,⟨le_rfl,min_le_left _ _⟩,⟨h.1,lt⟩,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact (hz'.1.not_ge (hz.2.le.trans (min_le_right _ _))).elim
  by_cases hr : J.hi < x
  · have lt := max_lt h.1 hr
    refine ⟨⟨max I.lo J.hi,I.hi,lt.trans h.2⟩,⟨le_max_left _ _,le_rfl⟩,⟨lt,h.2⟩,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact (hz'.2.not_ge ((le_max_right _ _).trans hz.1.le)).elim
  exact ⟨I,srefl _,h,fun _ => ⟨not_lt.mp hl,not_lt.mp hr⟩⟩

private theorem narrow_family (F : Finset Box) (h : T.hit x y) :
    ∃ B : Box, B.within T ∧ B.hit x y ∧ ∀ U ∈ F, B.meets U → AtPoint U x y := by
  induction F using Finset.induction_on with
  | empty => exact ⟨T,brefl _,h,by simp⟩
  | insert U F _ ih =>
    obtain ⟨A,ha,pa,good⟩ := ih
    obtain ⟨X,hx,px,gx⟩ := narrow_span pa.1 U.X
    obtain ⟨Y,hy,py,gy⟩ := narrow_span pa.2 U.Y
    have fit : (Box.mk X Y).within A := ⟨hx,hy⟩
    refine ⟨⟨X,Y⟩,btrans fit ha,⟨px,py⟩,?_⟩
    intro W hw meet
    rcases mem_insert.mp hw with e | hw'
    · subst W
      exact ⟨gx (xOverlap meet),gy (yOverlap meet)⟩
    exact good W hw' (meetUp fit (brefl W) meet)

def Dense (Q : Box) (F : Finset Box) :=
  ∀ R : Box, R.within Q → ∃ T ∈ F, R.meets T

theorem cover_point (dense : Dense Q F) (fit : T.within Q) (h : T.hit x y) :
    ∃ U ∈ F, AtPoint U x y := by
  obtain ⟨B,hb,_,good⟩ := narrow_family F h
  obtain ⟨U,hu,meet⟩ := dense _ (btrans hb fit)
  exact ⟨U,hu,good U hu meet⟩

private theorem forward (G : Finset Box) (X : Box → Span) (I : Span)
    (cover : ∀ z, I.hit z → ∃ C ∈ G, Closed (X C) z)
    (c : Box → Prop)
    (agree : ∀ C ∈ G, ∀ D ∈ G, ∀ z, Closed (X C) z → Closed (X D) z → (c C ↔ c D))
    (a b : ℝ) (ha : I.hit a) (hb : I.hit b) (ab : a ≤ b)
    (hA : A ∈ G) (hB : B ∈ G) (aa : Closed (X A) a) (bb : Closed (X B) b) :
    c A ↔ c B := by
  by_contra hn
  let left := G.filter fun T => (c A ↔ c T) ∧ (X T).lo ≤ b
  have al : A ∈ left := mem_filter.mpr ⟨hA,Iff.rfl,aa.1.trans ab⟩
  obtain ⟨M,hm,furthest⟩ := exists_max_image left (fun T => (X T).hi) ⟨A,al⟩
  obtain ⟨hm',same,hmlo⟩ := mem_filter.mp hm
  have gap : (X M).hi < (X B).lo := by
    by_contra! he
    have h1 : Closed (X M) (max (X M).lo (X B).lo) :=
      ⟨le_max_left _ _,max_le (X M).proper.le he⟩
    have h2 : Closed (X B) (max (X M).lo (X B).lo) :=
      ⟨le_max_right _ _,max_le (hmlo.trans bb.2) (X B).proper.le⟩
    exact hn (same.trans (agree M hm' B hB _ h1 h2))
  let right := G.filter fun T => (X M).hi < (X T).lo
  have br : B ∈ right := mem_filter.mpr ⟨hB,gap⟩
  obtain ⟨N,hn',nearest⟩ := exists_min_image right (fun T => (X T).lo) ⟨B,br⟩
  obtain ⟨z,mz,zn⟩ := exists_between (mem_filter.mp hn').2
  have zb : z ≤ b := zn.le.trans ((nearest B br).trans bb.1)
  have az : a < z := (aa.2.trans (furthest A al)).trans_lt mz
  obtain ⟨T,ht,zt⟩ := cover z ⟨ha.1.trans az,zb.trans_lt hb.2⟩
  have tm : (X T).lo ≤ (X M).hi := by
    by_contra! h
    exact zn.not_ge ((nearest T (mem_filter.mpr ⟨ht,h⟩)).trans zt.1)
  have mt := agree M hm' T ht (X M).hi ⟨(X M).proper.le,le_rfl⟩ ⟨tm,mz.le.trans zt.2⟩
  have tl : T ∈ left := mem_filter.mpr ⟨ht,same.trans mt,zt.1.trans zb⟩
  exact mz.not_ge (zt.2.trans (furthest T tl))

theorem along (G : Finset Box) (X : Box → Span) (I : Span)
    (cover : ∀ z, I.hit z → ∃ C ∈ G, Closed (X C) z)
    (c : Box → Prop)
    (agree : ∀ C ∈ G, ∀ D ∈ G, ∀ z, Closed (X C) z → Closed (X D) z → (c C ↔ c D))
    (a b : ℝ) (ha : I.hit a) (hb : I.hit b)
    (hA : A ∈ G) (hB : B ∈ G) (aa : Closed (X A) a) (bb : Closed (X B) b) :
    c A ↔ c B := by
  rcases le_total a b with le | ge
  · exact forward G X I cover c agree a b ha hb le hA hB aa bb
  exact (forward G X I cover c agree b a hb ha ge hB hA bb aa).symm

end Short.Tile
