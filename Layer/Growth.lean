module

public import Layer.Keys

@[expose] public section

/-! Explicit bound on the number of keys and on every solver input. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


def coords (g : ℕ) : Finset ℤ := Finset.Icc (-2 : ℤ) (4*(g:ℤ)+2)
def blocks (g : ℕ) : Finset Block := Fintype.piFinset fun _ : Bool => coords g ×ˢ coords g

def possible (g J b : ℕ) : Finset (Key b) :=
  let slots := Fintype.piFinset fun _ : Fin b => blocks g
  let ports := options (blocks g ×ˢ (univ : Finset Direction))
  let sums := Fintype.piFinset fun _ : Bool => range (capacity g * J + 1)
  slots ×ˢ (ports ×ˢ sums)

theorem coords_card (g : ℕ) : (coords g).card = 4*g+5 := by
  rw [coords,Int.card_Icc]
  omega

theorem blocks_card (g : ℕ) : (blocks g).card = (4*g+5)^4 := by
  simp only [blocks,Fintype.card_piFinset,prod_const,card_product,card_univ,
    Fintype.card_bool,coords_card]
  ring

theorem possible_card (g J t : ℕ) : (possible g J (bagBound t)).card ≤ keyBound g J t := by
  simp only [possible,card_product,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_bool,Fintype.card_fin,blocks_card,card_range,keyBound]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  apply (options_card _).trans
  simp [card_product,blocks_card,Direction,Fintype.card_prod]

theorem block_mem (a : A.OK) (e : Eligible A.plane i) : block A.plane i ∈ blocks A.g := by
  apply Fintype.mem_piFinset.mpr
  intro u
  have h := a.grid u
  have lo := lower_bound A.plane i u
  have hi := upper_bound A.plane i u
  have v := size_pos e u
  unfold bound at hi
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨lo,by change left A.plane i u ≤ _; omega⟩,
    mem_Icc.mpr ⟨lo.trans v.le,by change right A.plane i u ≤ _; omega⟩⟩

theorem key_mem (a : A.OK) {r : Record b} (sub : X ⊆ A.input)
    (v : r.valid A.plane X) : key A.plane A.profit r ∈ possible A.g A.J b := by
  have lu := v.1.trans sub
  apply mem_product.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_,mem_product.mpr ⟨?_,Fintype.mem_piFinset.mpr ?_⟩⟩
  · intro k
    exact block_mem a (a.eligible _ (lu (v.2.2.1 (core_mem.mpr ⟨k,rfl⟩))))
  · simp only [key]
    cases p : r.incoming with
    | none => exact none_mem _
    | some s =>
      obtain ⟨i,d⟩ := s
      exact some_mem (mem_product.mpr
        ⟨block_mem a (v.2.2.2.1 _ _ p).1,mem_univ _⟩)
  · intro q
    exact mem_range.mpr (Nat.lt_succ_of_le (total_bound a lu v.2.1 q))

theorem table_key_count (D : Plane) (w : Profits) (X : IDs) (R : Finset (Record b)) :
    ((table D w X R).pool.image (table D w X R).key).card ≤
      (R.image (key D w)).card := by
  let V := R.image (key D w)
  have sub : (table D w X R).pool.image (table D w X R).key ⊆ range V.card := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (number_lt (mem_image_of_mem _ (table_mem hi)))
  exact (card_le_card sub).trans (card_range _).le

theorem library_count (a : A.OK) (prev : Cache) (s : State) (X : IDs) :
    let T := A.library prev s X
    (T.pool.image T.key).card ≤ keyBound A.g A.J A.t := by
  apply (table_key_count _ _ _ _).trans
  apply le_trans _ (possible_card _ _ _)
  apply card_le_card
  intro k hk
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
  exact key_mem a (available_sub A s X) (mem_filter.mp hr).2

theorem library_size (a : A.OK) (prev : Cache) (s : State) (X : IDs) (i : ℕ) :
    (A.library prev s X).sizeBound A.g i ≤ growth A.g A.J A.t i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Table.sizeBound,Table.nextSize,growth]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (library_count a prev s X) (Nat.pow_le_pow_left (Nat.succ_le_succ ih) _)))

end Layer
