module

public import Short.Model

@[expose] public section

/-!
# A separator of faces with real coordinates

Give the faces integer IDs and rank their endpoints, retaining equalities.
The contact graph of their closures is exactly the resulting Net graph
on the IDs.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short.Tile

def Contact (A B : Box) : Prop :=
  (A.X.lo ≤ B.X.hi ∧ B.X.lo ≤ A.X.hi) ∧
  (A.Y.lo ≤ B.Y.hi ∧ B.Y.lo ≤ A.Y.hi)

def Joined (F : Finset Box) : Prop :=
  ∀ c : Box → Prop, (∀ A ∈ F, ∀ B ∈ F, Contact A B → (c A ↔ c B)) →
    ∀ A ∈ F, ∀ B ∈ F, c A ↔ c B

variable {F G : Finset Box} {Q A B : Box} {gx gy : Finset ℝ}

def code (F : Finset Box) (T : Box) : ℕ :=
  if ht : T ∈ F then (F.equivFin ⟨T,ht⟩).val else 0

def read (F : Finset Box) (Q : Box) (i : ℕ) : Box :=
  if hi : i < F.card then (F.equivFin.symm ⟨i,hi⟩).val else Q

private theorem read_code (Q : Box) (h : A ∈ F) : read F Q (code F A) = A := by
  rw [code,dite_eq_left h,read,dite_eq_left (F.equivFin ⟨A,h⟩).isLt]
  simp

private theorem code_injective (hg : G ⊆ F) : Set.InjOn (code F) ↑G := by
  intro T ht U hu h
  have e := congrArg (read F T) h
  rwa [read_code T (hg ht),read_code T (hg hu)] at e

def pos (g : Finset ℝ) (x : ℝ) : ℤ :=
  ((g.filter (· < x)).card : ℤ)

private theorem pos_lt {x y : ℝ} (hx : x ∈ gx) (h : x < y) :
    pos gx x < pos gx y := by
  have sub : gx.filter (· < x) ⊆ gx.filter (· < y) := by
    intro z hz
    have h' := mem_filter.mp hz
    exact mem_filter.mpr ⟨h'.1,h'.2.trans h⟩
  have hn : x ∉ gx.filter (· < x) := fun h' => lt_irrefl _ (mem_filter.mp h').2
  have hlt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,hn⟩)
  exact Int.ofNat_lt.mpr hlt

private theorem pos_le {x y : ℝ} (h : x ≤ y) : pos gx x ≤ pos gx y := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro z hz
  have h' := mem_filter.mp hz
  exact mem_filter.mpr ⟨h'.1,h'.2.trans_le h⟩

private theorem unrank {x y : ℝ} (h : pos gx x < pos gx y) : x < y :=
  lt_of_not_ge fun hy => h.not_ge (pos_le hy)

def lo (gx gy : Finset ℝ) (T : Box) : Bool → ℤ
  | false => pos gx T.X.lo
  | true  => pos gy T.Y.lo

def hi (gx gy : Finset ℝ) (T : Box) : Bool → ℤ
  | false => pos gx T.X.hi
  | true  => pos gy T.Y.hi

private theorem ranked_boxes (pieces : Pieces Q F) (grid : ∀ T ∈ F, OnGrid gx gy T) :
    Net.Rectangles (F.image (code F)) (fun i => lo gx gy (read F Q i))
      (fun i => hi gx gy (read F Q i)) := by
  constructor
  · intro i hiv a
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hiv
    simp only [read_code Q ht]
    cases a
    · exact pos_lt (grid T ht).1.1 T.X.proper
    exact pos_lt (grid T ht).2.1 T.Y.proper
  intro i hiv j hjv ne hit
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hiv
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hjv
  have hx := hit false
  have hy := hit true
  simp only [read_code Q ht,read_code Q hu] at hx hy
  apply ne
  apply congrArg
  exact pieces.apart T ht U hu (meet_of_overlap
    (overlap_of_bounds (unrank hx.1) (unrank hx.2))
    (overlap_of_bounds (unrank hy.1) (unrank hy.2)))

private theorem indexed_connected (Q : Box) (gx gy : Finset ℝ)
    (hg : G ⊆ F) (conn : Joined G) :
    Net.Connected (Net.Touch (fun i => lo gx gy (read F Q i))
      (fun i => hi gx gy (read F Q i))) (G.image (code F)) := by
  intro c hc i hi' j hj'
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hi'
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hj'
  refine conn (fun X => c (code F X)) ?_ T ht U hu
  intro A ha B hb e
  apply hc _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
  intro a
  simp only [read_code Q (hg ha),read_code Q (hg hb)]
  cases a
  · exact ⟨pos_le e.1.1,pos_le e.1.2⟩
  exact ⟨pos_le e.2.1,pos_le e.2.2⟩

private theorem indexed_sum (Q : Box) (w : Box → ℝ) (hg : G ⊆ F) :
    (∑ i ∈ G.image (code F), w (read F Q i)) = ∑ T ∈ G, w T := by
  rw [sum_image (code_injective hg)]
  exact sum_congr rfl fun T ht => congrArg w (read_code Q (hg ht))

theorem separate (sep : Net.RectSep) (pieces : Pieces Q F)
    (grid : ∀ T ∈ F, OnGrid gx gy T) (w : Box → ℝ) (hw : ∀ T ∈ F, 0 ≤ w T) :
    ∃ D ⊆ F, D.card ≤ 512 * (F.card.sqrt + 1) ∧
      ∀ G ⊆ F \ D, Joined G → 2 * (∑ T ∈ G, w T) ≤ ∑ T ∈ F, w T := by
  have nn : ∀ i ∈ F.image (code F), 0 ≤ w (read F Q i) := by
    intro i hi
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hi
    simp only [read_code Q ht]
    exact hw T ht
  obtain ⟨U,hu,hsize,bal⟩ := sep _ _ _ (fun i => w (read F Q i))
    (ranked_boxes pieces grid) nn
  let D := F.filter fun T => code F T ∈ U
  have sub : D ⊆ F := filter_subset _ _
  refine ⟨D,sub,?_,?_⟩
  · have le : D.card ≤ U.card := card_le_card_of_injOn (code F)
      (fun _ ht => (mem_filter.mp ht).2) (code_injective sub)
    rw [card_image_of_injOn (code_injective (Subset.refl F))] at hsize
    exact le.trans hsize
  intro G hg conn
  have hgf : G ⊆ F := hg.trans sdiff_subset
  have hi : G.image (code F) ⊆ F.image (code F) \ U := by
    intro i hi'
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hi'
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ (hgf ht),fun h =>
      (mem_sdiff.mp (hg ht)).2 (mem_filter.mpr ⟨hgf ht,h⟩)⟩
  have bound := bal _ hi (indexed_connected Q gx gy hgf conn)
  rw [indexed_sum Q w hgf,indexed_sum Q w (Subset.refl F)] at bound
  exact bound

end Short.Tile
