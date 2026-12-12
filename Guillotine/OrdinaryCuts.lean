module

public import Guillotine.GapMarks
public import Guillotine.WallGeometry

@[expose] public section

/-!
All the coordinates of a plan are specified before choosing the fillings
of the child boxes. Only a child with the appropriate endpoint in a wall
region is charged for that wall. Other children are charged along their
two balanced search paths.
-/
noncomputable section
namespace Guillotine.Ordinary
open Finset
open scoped Classical

/-- The left-protecting suffix, giving priority to the prefix in a tie. -/
def lastZone (b : ℕ) (B R : Finset ℝ) (x : ℝ) : Prop :=
  First (α := ℝᵒᵈ) b B R x ∧ ¬ First b B R x

/-- The right-protecting prefix in reflected coordinates. -/
def mirrorZone (b : ℕ) (B R : Finset ℝ) (x : ℝ) : Prop := First b B R (-x)

def wallChild (b : ℕ) (B R : Finset ℝ) (q : Rect) : Prop :=
  First b B R q.x.r ∨ lastZone b B R q.x.l

def vertical (b : ℕ) (A : Finset Rect) (B R J : Finset ℝ) (P : ℝ → Finset ℝ)
    (q : Rect) : Finset ℝ :=
  if wallChild b B R q then inside B q.x.l q.x.r ∪ sides A
  else inside B q.x.l q.x.r ∪ along b B R J P q.x.l q.x.r ∪
    along (α := ℝᵒᵈ) b B R J P q.x.r q.x.l

def horizontal (b : ℕ) (A C : Finset Rect) (B R : Finset ℝ) (t : ℝ)
    (q : Rect) : Finset ℝ :=
  if First b B R q.x.r then wallY true (mirrorZone b B R) A C t q
  else if lastZone b B R q.x.l then wallY false (lastZone b B R) A C t q
  else ∅

variable {A C : Finset Rect} {B R J : Finset ℝ} {P : ℝ → Finset ℝ}
  {q : Rect} {b k : ℕ} {t : ℝ}

lemma last_up (b : ℕ) (B R : Finset ℝ) :
    ∀ x z, x ≤ z → lastZone b B R x → lastZone b B R z := by
  intro x z xz h
  exact ⟨h.1.down xz,fun e => h.2 (e.down xz)⟩

lemma mirror_up (b : ℕ) (B R : Finset ℝ) :
    ∀ x z, x ≤ z → mirrorZone b B R x → mirrorZone b B R z :=
  fun _ _ xz h => First.down h (neg_le_neg xz)

lemma black_sub : inside B q.x.l q.x.r ⊆ vertical b A B R J P q := by
  unfold vertical
  split
  · exact subset_union_left
  · exact Subset.trans subset_union_left subset_union_left

lemma right_pay (b : ℕ) (A C : Finset Rect) (B R J : Finset ℝ)
    (P : ℝ → Finset ℝ) (t : ℝ) :
    ∀ q ∈ C, mirrorZone b B R (view true q).l →
      sides A ⊆ vertical b A B R J P q ∧
      wallY true (mirrorZone b B R) A C t q ⊆ horizontal b A C B R t q := by
  intro q _ h
  have g : First b B R q.x.r := by simpa [mirrorZone,view] using h
  have j : wallChild b B R q := Or.inl g
  rw [vertical,ite_eq_left j,horizontal,ite_eq_left g]
  exact ⟨subset_union_right,Subset.rfl⟩

lemma left_pay (b : ℕ) (A C : Finset Rect) (B R J : Finset ℝ)
    (P : ℝ → Finset ℝ) (t : ℝ) :
    ∀ q ∈ C, lastZone b B R (view false q).l →
      sides A ⊆ vertical b A B R J P q ∧
      wallY false (lastZone b B R) A C t q ⊆ horizontal b A C B R t q := by
  intro q _ h
  change lastZone b B R q.x.l at h
  have g : ¬First b B R q.x.r := fun e => h.2 (e.down q.x.pos.le)
  have j : wallChild b B R q := Or.inr h
  rw [vertical,ite_eq_left j,horizontal,ite_eq_right g,ite_eq_left h]
  exact ⟨subset_union_right,Subset.rfl⟩

lemma horizontal_card : (horizontal b A C B R t q).card ≤ 2 := by
  unfold horizontal
  split
  · exact heights_card _ _
  split
  · exact heights_card _ _
  · simp

lemma few_marks (tag : wallChild b B R q) :
    (inside B q.x.l q.x.r).card < b ∧ inside R q.x.l q.x.r = ∅ := by
  rcases tag with g|g
  · exact ⟨g.few _,g.empty _⟩
  · have a := g.1.few q.x.r
    have e := g.1.empty q.x.r
    rw [inside_dual B q.x.l q.x.r] at a
    rw [inside_dual R q.x.l q.x.r] at e
    exact ⟨a,e⟩

lemma recolor {D E : Finset ℝ} : E ⊆ D ∪ E \ D := by
  intro x hx
  by_cases k : x ∈ D
  · exact mem_union_left _ k
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,k⟩)

lemma next_wall (small : A.card ≤ k) (tag : wallChild (width k) B R q) :
    Next k B R q (vertical (width k) A B R J P q)
      (horizontal (width k) A C B R t q) := by
  obtain ⟨few,empty⟩ := few_marks tag
  let D := inside B q.x.l q.x.r
  let E := sides A \ D
  have eb : E.card ≤ 2*k := (card_le_card sdiff_subset).trans
    ((sides_bound A).trans (Nat.mul_le_mul_left 2 small))
  have db : D.card ≤ 2 * width k := by change D.card < _ at few; omega
  refine ⟨D,E,disjoint_sdiff,Safe.thin (Nat.size_le_size eb) db,eb,Subset.rfl,
    ?_,Or.inr ⟨few,empty,?_,horizontal_card⟩⟩
  · rw [empty]
    exact empty_subset _
  · rw [vertical,ite_eq_left tag]
    exact union_subset subset_union_left recolor

lemma next_balanced (small : A.card ≤ k) (dj : Disjoint B R)
    (safe : Safe (width k) (hgt k) B R) (few : R.card ≤ 2*k)
    (m : Medians B R J) (s : Search (sides A) P)
    (tag : ¬wallChild (width k) B R q) :
    Next k B R q (vertical (width k) A B R J P q)
      (horizontal (width k) A C B R t q) := by
  let N := along (width k) B R J P q.x.l q.x.r
  let M := along (α := ℝᵒᵈ) (width k) B R J P q.x.r q.x.l
  let D := inside B q.x.l q.x.r ∪ N ∪ M
  let E := inside R q.x.l q.x.r \ D
  have len : ∀ z, (P z).card + 1 ≤ width k := by
    intro z
    have len : (P z).card ≤ hgt k := (s.bound z).trans
      (Nat.size_le_size ((sides_bound A).trans (Nat.mul_le_mul_left 2 small)))
    unfold width
    omega
  have en : E ⊆ inside R q.x.l q.x.r := sdiff_subset
  have er : E ⊆ R := Subset.trans en (filter_subset _ _)
  have cn : N.card ≤ width k := (m.along_card _ _ _ _).trans (len _)
  have cm : M.card ≤ width k := (m.reverse.along_card _ _ _ _).trans (len _)
  have step : Safe (width k) (hgt k) D E :=
    balanced safe (Nat.size_le_size few) en cn cm
      (m.along_end dj _ _ _ _) (m.reverse.along_end dj _ _ _ _)
  refine ⟨D,E,disjoint_sdiff,step,(card_le_card er).trans few,
    Subset.trans subset_union_left subset_union_left,recolor,Or.inl ⟨er,?_,?_⟩⟩
  · rw [horizontal,ite_eq_right (fun h => tag (Or.inl h)),ite_eq_right (fun h => tag (Or.inr h))]
  · rw [vertical,ite_eq_right tag]

lemma next_cuts (small : A.card ≤ k) (dj : Disjoint B R)
    (safe : Safe (width k) (hgt k) B R) (few : R.card ≤ 2*k)
    (m : Medians B R J) (s : Search (sides A) P) :
    Next k B R q (vertical (width k) A B R J P q)
      (horizontal (width k) A C B R t q) := by
  by_cases h : wallChild (width k) B R q
  · exact next_wall small h
  · exact next_balanced small dj safe few m s h

end Guillotine.Ordinary
