module

public import Small.Core

@[expose] public section

/-!
# Local grid and cut menu

The grid is built once per short-list call. A window is a pair of endpoints
on each axis, allowed to have empty interior. All recurrences use this grid.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short

abbrev Grid := Bool → Finset ℝ
abbrev Window := Bool → ℝ × ℝ
abbrev Cut := Bool × ℝ

def along (a : Bool) (T : Box) : Span := if a then T.Y else T.X
def frame (T : Box) : Window := fun a => ((along a T).lo,(along a T).hi)

def coords (B : Problem) (V : Ids) : Grid := fun a =>
  insert (along a B.Q).lo (insert (along a B.Q).hi
    (V.image (fun i => (along a (B.rect i)).lo) ∪
     V.image (fun i => (along a (B.rect i)).hi)))

def windows (G : Grid) : Finset Window :=
  Fintype.piFinset fun a => G a ×ˢ G a

def cuts (G : Grid) : Finset Cut :=
  (G false).image (Prod.mk false) ∪ (G true).image (Prod.mk true)

variable {B : Problem} {V : Ids} {G : Grid} {t : Window} {Q : Box} {c : Cut}

theorem coords_card (B : Problem) (V : Ids) (a : Bool) :
    (coords B V a).card ≤ 2 * (V.card+1) := by
  let L := V.image fun i => (along a (B.rect i)).lo
  let R := V.image fun i => (along a (B.rect i)).hi
  have u := (card_union_le L R).trans
    (Nat.add_le_add (show L.card ≤ V.card from card_image_le)
      (show R.card ≤ V.card from card_image_le))
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right u 1)) 1).trans (by omega))

theorem windows_card (G : Grid) :
    (windows G).card = (G false).card ^ 2 * (G true).card ^ 2 := by
  simp only [windows,Fintype.card_piFinset,Fintype.prod_bool,card_product,pow_two]
  exact Nat.mul_comm _ _

theorem cuts_card (G : Grid) : (cuts G).card ≤ (G false).card + (G true).card :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem mem_cuts : c ∈ cuts G ↔ c.2 ∈ G c.1 := by
  obtain ⟨a,z⟩ := c
  cases a <;> simp [cuts]

theorem mem_windows :
    t ∈ windows G ↔ ∀ a, (t a).1 ∈ G a ∧ (t a).2 ∈ G a := by
  simp only [windows,Fintype.mem_piFinset,mem_product]

theorem on_grid : frame Q ∈ windows G ↔ OnGrid (G false) (G true) Q := by
  rw [mem_windows]
  constructor
  · exact fun h => ⟨h false,h true⟩
  rintro ⟨x,y⟩ a
  cases a
  · exact x
  exact y

theorem root_grid (B : Problem) (V : Ids) :
    frame B.Q ∈ windows (coords B V) := by
  apply mem_windows.mpr
  intro a
  exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩

def On (B : Problem) (G : Grid) (V : Ids) :=
  ∀ i ∈ V, frame (B.rect i) ∈ windows G

theorem On.sub {I : Ids} (h : On B G V) (s : I ⊆ V) : On B G I :=
  fun i hi => h i (s hi)

theorem list_grid (B : Problem) (V : Ids) : On B (coords B V) V := by
  intro i hi
  apply mem_windows.mpr
  intro a
  exact ⟨mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem (fun j => (along a (B.rect j)).lo) hi))),
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem (fun j => (along a (B.rect j)).hi) hi)))⟩

/-- Invalid raw corners reuse the board, which is already in the menu. -/
def asBox (Q : Box) (t : Window) : Box :=
  if x : (t false).1 < (t false).2 then
    if y : (t true).1 < (t true).2 then
      ⟨⟨_,_,x⟩,⟨_,_,y⟩⟩
    else Q
  else Q

def boxes (Q : Box) (G : Grid) : Finset Box :=
  (windows G).image (asBox Q)

theorem mem_boxes {T : Box} (h : OnGrid (G false) (G true) T) : T ∈ boxes Q G := by
  refine mem_image.mpr ⟨frame T,on_grid.mpr h,?_⟩
  have x : (frame T false).1 < (frame T false).2 := T.X.proper
  have y : (frame T true).1 < (frame T true).2 := T.Y.proper
  unfold asBox
  rw [dite_eq_left x,dite_eq_left y]
  rfl

/-- Extend a trial by one grid box or leave it unchanged. -/
def trials (A : Finset Box) : ℕ → Finset (Finset Box)
  | 0 => {∅}
  | k+1 =>
    let P := trials A k
    ((A ×ˢ P).image fun x => insert x.1 x.2) ∪ P

theorem mem_trials {A D : Finset Box} {k : ℕ} (s : D ⊆ A) (h : D.card ≤ k) :
    D ∈ trials A k := by
  induction k generalizing D with
  | zero =>
    have := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [trials,this]
  | succ k ih =>
    rw [trials]
    by_cases e : D.card ≤ k
    · exact mem_union_right _ (ih s e)
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < D.card by omega)
    have smaller : (D.erase T).card ≤ k := by rw [card_erase_of_mem ht]; omega
    exact mem_union_left _ (mem_image.mpr ⟨(T,D.erase T),
      mem_product.mpr ⟨s ht,ih ((erase_subset _ _).trans s) smaller⟩,insert_erase ht⟩)

theorem trials_card (A : Finset Box) (k : ℕ) : (trials A k).card ≤ (A.card+1)^k := by
  induction k with
  | zero => simp [trials]
  | succ k ih =>
    rw [trials,pow_succ',Nat.succ_mul]
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_) ih)
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

end Short
