module

public import Layer.Algorithm
public import Faces.Solution
public import Library.Swap

@[expose] public section

/-! Finite indexing, padded tuples, and elementary packing arithmetic. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


abbrev Instance.OK (A : Instance) := Input A.plane A.input A.profit A.g A.J
abbrev Instance.Solves (A : Instance) (θ : ℝ) (f : Solver) :=
  ShortLists A.plane A.input A.profit θ f

section Index
variable {α : Type*} {S : Finset α} {a a' : α}

theorem number_lt (ha : a ∈ S) : number S a < S.card := by
  unfold number
  rw [dite_eq_left ha]
  exact Fin.isLt _

theorem number_inj (ha : a ∈ S) (ha' : a' ∈ S) (eq : number S a = number S a') : a = a' := by
  unfold number at eq
  rw [dite_eq_left ha,dite_eq_left ha'] at eq
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext eq))

theorem look_number [Inhabited α] (ha : a ∈ S) : look S (number S a) = a := by
  unfold look
  rw [dite_eq_left (number_lt ha)]
  have eq : (⟨number S a,number_lt ha⟩ : Fin S.card) = S.equivFin ⟨a,ha⟩ := by
    apply Fin.ext
    simp [number,ha]
  rw [eq,Equiv.symm_apply_apply]

theorem look_mem [Inhabited α] (hi : i < S.card) : look S i ∈ S := by
  unfold look
  rw [dite_eq_left hi]
  exact Subtype.property _

theorem options_card (S : Finset α) : (options S).card ≤ S.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem none_mem (S : Finset α) : none ∈ options S := mem_insert_self _ _

theorem some_mem (ha : a ∈ S) : some a ∈ options S :=
  mem_insert_of_mem (mem_image_of_mem some ha)

theorem combination {Y : α → IDs} {L : α → Finset IDs}
    (h : ∀ a ∈ S, Y a ∈ L a) : S.biUnion Y ∈ combinations S L := by
  refine mem_image.mpr ⟨fun a => Y a.val,
    Fintype.mem_piFinset.mpr (fun a => h _ a.property),?_⟩
  ext i
  simp only [mem_biUnion,mem_univ,true_and]
  exact ⟨fun ⟨a,v⟩ => ⟨a.val,a.property,v⟩,fun ⟨a,ha,v⟩ => ⟨⟨a,ha⟩,v⟩⟩

end Index

theorem core_mem {v : Fin b → ℕ} : x ∈ core v ↔ ∃ k, x = v k := by
  simp only [core,mem_image,mem_univ,true_and,eq_comm]

theorem core_card (v : Fin b → ℕ) : (core v).card ≤ b :=
  card_image_le.trans (by simp)

theorem core_sub {v : Fin b → ℕ} (hv : v ∈ names U b) : core v ⊆ U := by
  intro i hi
  obtain ⟨k,rfl⟩ := core_mem.mp hi
  exact Fintype.mem_piFinset.mp hv k

theorem names_card (U : IDs) (b : ℕ) : (names U b).card = U.card ^ b := by
  simp [names,Fintype.card_piFinset]

theorem pad (sub : I ⊆ U) (n : I.Nonempty) (bound : I.card ≤ b) :
    ∃ v ∈ names U b, core v = I := by
  obtain ⟨x,hx⟩ := n
  let v (k : Fin b) := if k.val < I.card then look I k.val else x
  have legal (k) : v k ∈ I := by
    unfold v
    split_ifs with h
    · exact look_mem h
    · exact hx
  refine ⟨v,Fintype.mem_piFinset.mpr fun k => sub (legal k),?_⟩
  ext i
  rw [core_mem]
  constructor
  · rintro ⟨k,rfl⟩
    exact legal k
  · intro hi
    refine ⟨⟨number I i,(number_lt hi).trans_le bound⟩,?_⟩
    simp only [v,ite_eq_left (number_lt hi),look_number hi]

theorem eligible_of_in (a : A.OK) (hi : I ⊆ A.input) : ∀ x ∈ I, Eligible A.plane x :=
  fun _ hx => a.eligible _ (hi hx)

theorem pack_card (a : A.OK) (hi : I ⊆ A.input) (hp : Packed A.plane I) :
    I.card ≤ capacity A.g :=
  packing_size _ _ a.grid (eligible_of_in a hi) hp

theorem total_bound (a : A.OK) (hi : I ⊆ A.input) (hp : Packed A.plane I) (q : Bool) :
    total A.profit q I ≤ capacity A.g * A.J := by
  calc
    _ ≤ ∑ _ ∈ I, A.J := sum_le_sum fun i h => a.bound _ (hi h) q
    _ = I.card * A.J := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (pack_card a hi hp)

@[simp] theorem total_empty (w : Profits) (q : Bool) : total w q ∅ = 0 := by simp [total]

theorem total_union (w : Profits) (q : Bool) (h : Disjoint X Y) :
    total w q (X ∪ Y) = total w q X + total w q Y := sum_union h

theorem total_biUnion {α : Type*} (w : Profits) (q : Bool) {S : Finset α} {T : α → IDs}
    (h : (↑S : Set α).PairwiseDisjoint T) :
    total w q (S.biUnion T) = ∑ a ∈ S, total w q (T a) := sum_biUnion h

theorem pack_join (hp : Packed D X) (hq : Packed D Y)
    (clear : ∀ x ∈ X, ∀ y ∈ Y, ¬ Meets D x y) : Packed D (X ∪ Y) := by
  intro i hi j hj ne
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
  · exact hp _ a _ b ne
  · exact clear _ a _ b
  · exact fun m => clear _ b _ a (meets_symm m)
  · exact hq _ a _ b ne

theorem apart_of_clear (clear : ∀ x ∈ X, ∀ y ∈ Y, ¬ Meets D x y) : Disjoint X Y :=
  disjoint_left.mpr fun _ hx hy => clear _ hx _ hy (meets_self _ _)

theorem allowed_sub (A : Instance) (s : State) : A.allowed s ⊆ A.input := filter_subset _ _

theorem available_sub (A : Instance) (s : State) (X : IDs) :
    A.available s X ⊆ A.input := (filter_subset _ _).trans (allowed_sub ..)

theorem allows_of_sub (h : I ⊆ A.allowed s) : ∀ i ∈ I, s.Allows A.plane i :=
  fun _ hi => (mem_filter.mp (h hi)).2

theorem empty_legal (A : Instance) (s : State) : A.admissible s ∅ :=
  ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩

theorem drop_join (hx : A.admissible s X) (hy : Y ⊆ A.available s X)
    (hp : Packed A.plane Y) : A.admissible s (X ∪ Y) :=
  ⟨union_subset hx.1 (hy.trans (filter_subset _ _)),pack_join hx.2 hp
    fun _ a _ b m => (mem_filter.mp (hy b)).2 _ a (meets_symm m)⟩

end Layer
