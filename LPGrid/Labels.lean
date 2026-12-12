module

public import LPGrid.Endpoints

@[expose] public section

/-!
# Ordered label table

Set aside a shortest remaining rectangle, evaluate the smaller table
once, then add that rectangle. The completed table is a list of triples
of index, label and witnessing abscissa. Strict vertical predecessors
always have greater height.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPGrid
open Geo

abbrev Entry := ℕ × ℝ
abbrev Table := List (ℕ × Entry)

def read (T : Table) (i : ℕ) : Entry := (T.lookup i).getD (0,0)
def values (T : Table) (i : ℕ) := (read T i).1
def witnesses (T : Table) (i : ℕ) := (read T i).2

def scores (s : Family) (R : Rectangles) (m : Mass) (L : ℕ) (T : Table) (i : ℕ) :=
  (columns s R i).image fun z => (atX s R m L (values T) i z,z)

def pick (s : Family) (R : Rectangles) (m : Mass) (L : ℕ) (T : Table) (i : ℕ) :=
  top Prod.fst ((0,0) : Entry) (scores s R m L T i)

def height (R : Rectangles) (i : ℕ) := (R i).Y.hi - (R i).Y.lo

def fill (s : Family) (R : Rectangles) (m : Mass) (L : ℕ) : ℕ → Family → Table
  | 0, _ => []
  | n+1, t =>
    if h : t.Nonempty then
      let i := (exists_min_image t (height R) h).choose
      let T := fill s R m L n (t.erase i)
      (i,pick s R m L T i) :: T
    else []

variable {s t : Family} {R : Rectangles} {m : Mass} {L i j n : ℕ} {T : Table}

theorem scores_card (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (T : Table) (i : ℕ) : (scores s R m L T i).card ≤ s.card :=
  card_image_le.trans (columns_card _ _ _)

theorem read_new (T : Table) (i : ℕ) (e : Entry) : read ((i,e) :: T) i = e := by
  simp [read]

theorem read_old (T : Table) (e : Entry) (h : j ≠ i) :
    read ((i,e) :: T) j = read T j := by
  simp [read,List.lookup_cons,beq_eq_false_iff_ne.mpr h]

theorem pick_spec (R : Rectangles) (m : Mass) (L : ℕ) (T : Table) (hi : i ∈ s) :
    let e := pick s R m L T i
    (R i).X.Hit e.2 ∧ e.1 = atX s R m L (values T) i e.2 ∧
      ∀ x, (R i).X.Hit x → atX s R m L (values T) i x ≤ e.1 := by
  have ne : (scores s R m L T i).Nonempty := by
    obtain ⟨z,hz,_⟩ := shift_label m L (values T) hi (R := R) (hit_lo _)
    exact ⟨_,mem_image_of_mem (fun y => (atX s R m L (values T) i y,y)) hz⟩
  obtain ⟨mem,max⟩ := top_spec Prod.fst ((0,0) : Entry) ne
  dsimp only
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,hz,e⟩ := mem_image.mp mem
    rw [pick,← e]
    exact (mem_filter.mp hz).2
  · obtain ⟨z,_,e⟩ := mem_image.mp mem
    rw [pick,← e]
  intro x hx
  obtain ⟨z,hz,ge⟩ := shift_label m L (values T) hi hx
  exact ge.trans (max _ (mem_image_of_mem (fun y => (atX s R m L (values T) i y,y)) hz))

theorem fill_length (s : Family) (R : Rectangles) (m : Mass) (L n : ℕ) (t : Family) :
    (fill s R m L n t).length = min n t.card := by
  induction n generalizing t with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill]
    split
    · rename_i h
      have a := (exists_min_image t (height R) h).choose_spec.1
      rw [List.length_cons,ih,card_erase_of_mem a]
      have := card_pos.mpr h
      omega
    · rename_i h
      simp [not_nonempty_iff_eq_empty.mp h]

private theorem insert_spec (sub : t ⊆ s) (hi : i ∈ t)
    (lowest : ∀ j ∈ t, height R i ≤ height R j)
    (old : ∀ j ∈ t.erase i, HasLabel s R m L (values T) (witnesses T) j) :
    let T' := (i,pick s R m L T i) :: T
    ∀ j ∈ t, HasLabel s R m L (values T') (witnesses T') j := by
  let e := pick s R m L T i
  let T' := (i,e) :: T
  have same (j : ℕ) (hj : j ∈ t) (z : ℝ) :
      atX s R m L (values T') j z = atX s R m L (values T) j z := by
    apply atX_congr
    intro k span
    have ne : k ≠ i := by
      intro eq
      subst k
      have h := lowest j hj
      unfold height at h
      linarith [span.1,span.2]
    exact congrArg Prod.fst (read_old T e ne)
  intro _ j hj
  change HasLabel s R m L (values T') (witnesses T') j
  unfold HasLabel
  simp only [same j hj]
  by_cases he : j = i
  · subst j
    simpa only [values,witnesses,T',read_new,e] using pick_spec R m L T (sub hi)
  simpa only [HasLabel,values,witnesses,T',read_old T e he] using
    old j (mem_erase.mpr ⟨he,hj⟩)

theorem fill_spec (R : Rectangles) (m : Mass) (L : ℕ) (sub : t ⊆ s) (size : t.card ≤ n) :
    let T := fill s R m L n t
    ∀ i ∈ t, HasLabel s R m L (values T) (witnesses T) i := by
  induction n generalizing t with
  | zero =>
    intro _ i hi
    have := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
    omega
  | succ n ih =>
    rw [fill]
    split
    · rename_i h
      obtain ⟨hi,min⟩ := (exists_min_image t (height R) h).choose_spec
      exact insert_spec sub hi min
        (ih ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem hi]; omega))
    · rename_i h
      exact fun i hi => (h ⟨i,hi⟩).elim

def labels (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hd : DepthAtMost s R m (4^L)) : Labels s R m L :=
  let T := fill s R m L s.card s
  ⟨values T,witnesses T,fill_spec R m L (Subset.refl _) le_rfl,hm,hd⟩

end MWISR.LPGrid
