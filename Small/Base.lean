module

public import Small.Table

@[expose] public section

/-!
# Zero or one ordinary member

Guess the ordinary part and run the protected table on the remaining
compatible labels. This step loses neither kind of profit.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

variable {B : Problem} {D : PackingGrid.Plane} {U I O V : Ids} {G : Grid}
  {rank : Span → ℕ} {a : ℝ}

theorem Valid.ord (b : Valid B D U rank) (s : I ⊆ U) :
    Layer.total B.w false (I \ B.prot) = Layer.total B.w false I := by
  apply sum_subset sdiff_subset
  intro i hi hn
  exact (b.weights i (s hi)).1 (by_contra fun n => hn (mem_sdiff.mpr ⟨hi,n⟩))

theorem Valid.pro (b : Valid B D U rank) (s : I ⊆ U) :
    Layer.total B.w true (I ∩ B.prot) = Layer.total B.w true I := by
  apply sum_subset inter_subset_left
  intro i hi hn
  exact (b.weights i (s hi)).2 fun h => hn (mem_inter.mpr ⟨hi,h⟩)

def compatible (B : Problem) (V O : Ids) : Ids :=
  (V ∩ B.prot).filter fun j => ∀ i ∈ O, ¬ (B.rect i).meets (B.rect j)

def protect (B : Problem) (G : Grid) (V : Ids) : Ids :=
  Table.lookup (Table.build B V G V.card) (frame B.Q)

def base (B : Problem) (G : Grid) (V : Ids) : Finset Ids :=
  (tiny (V \ B.prot)).image fun O => O ∪ protect B G (compatible B V O)

theorem base_card (B : Problem) (G : Grid) (V : Ids) :
    (base B G V).card ≤ V.card + 1 :=
  card_image_le.trans ((tiny_card _).trans
    (Nat.add_le_add_right (card_le_card sdiff_subset) 1))

theorem protect_legal (V : Ids) (h : frame B.Q ∈ windows G) :
    protect B G V ⊆ V ∧ Pack B (protect B G V) := by
  obtain ⟨s,p⟩ := Table.legal B V V.card h
  exact ⟨s.trans (Table.fits_sub _ _ _),p⟩

theorem base_legal (V : Ids) (h : frame B.Q ∈ windows G) : Legal B V (base B G V) := by
  intro J hj
  obtain ⟨O,ho,rfl⟩ := mem_image.mp hj
  obtain ⟨s,k⟩ := mem_tiny.mp ho
  obtain ⟨u,p⟩ := protect_legal (compatible B V O) h
  have sep : Separate B O (protect B G (compatible B V O)) :=
    fun i hi _ hj => (mem_filter.mp (u hj)).2 i hi
  exact ⟨union_subset (s.trans sdiff_subset)
    (u.trans ((filter_subset _ _).trans inter_subset_left)),sep.packed (pack_small B k) p⟩

theorem protected_opt (b : Valid B D U rank) (v : V ⊆ U ∩ B.prot) (g : On B G V)
    (h : frame B.Q ∈ windows G) (s : I ⊆ V) (p : Pack B I) :
    Layer.total B.w true I ≤ Layer.total B.w true (protect B G V) := by
  apply Table.optimum b v g h _ p ((card_le_card s).trans (Nat.le_succ _))
  intro i hi
  have f := b.fit i (mem_inter.mp (v (s hi))).1
  refine mem_filter.mpr ⟨s hi,fun a => ?_⟩
  cases a
  · exact f.1
  exact f.2

theorem base_works (b : Valid B D U rank) (v : V ⊆ U) (g : On B G V)
    (h : frame B.Q ∈ windows G) (s : I ⊆ V) (p : Pack B I)
    (small : (I \ B.prot).card ≤ 1) (ha : a ≤ 1) :
    ∃ Y ∈ base B G V, Layer.preserves B.w a I Y := by
  let O := I \ B.prot
  let A := compatible B V O
  have sub : A ⊆ V ∩ B.prot := filter_subset _ _
  have t : I ∩ B.prot ⊆ A := by
    intro j hj
    obtain ⟨ji,jp⟩ := mem_inter.mp hj
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨s ji,jp⟩,?_⟩
    intro i hi meet
    obtain ⟨ii,ip⟩ := mem_sdiff.mp hi
    exact ip ((p i ii j ji meet).symm ▸ jp)
  have o : O ∈ tiny (V \ B.prot) := mem_tiny.mpr ⟨sdiff_subset_sdiff s (Subset.refl _),small⟩
  have good := protected_opt b (sub.trans (inter_subset_inter v (Subset.refl _)))
    (g.sub (sub.trans inter_subset_left)) h t (p.mono inter_subset_left)
  refine ⟨O ∪ protect B G A,mem_image.mpr ⟨O,o,rfl⟩,?_,?_⟩
  · apply le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) ha)
    rw [← b.ord (s.trans v)]
    exact Nat.cast_le.mpr (total_sub _ _ subset_union_left)
  rw [← b.pro (s.trans v)]
  exact good.trans (total_sub _ _ subset_union_right)

end Short
