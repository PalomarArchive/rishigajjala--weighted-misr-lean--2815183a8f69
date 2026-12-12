module

public import Faces.Clean

@[expose] public section

/-! Components of the finite graph of closed-block contacts. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {M Z : IDs} {U : Finset IDs}

def Link (D : Plane) (I : IDs) (i j : ℕ) : Prop :=
  ∀ f : ℕ → Prop, (∀ x ∈ I, ∀ y ∈ I, Contact D x y → (f x ↔ f y)) → (f i ↔ f j)

def component (D : Plane) (I : IDs) (i : ℕ) : IDs := I.filter (Link D I i)

def parts (D : Plane) (I : IDs) : Finset IDs := I.image (component D I)

theorem Link.refl (D : Plane) (I : IDs) (i : ℕ) : Link D I i i :=
  fun _ _ => Iff.rfl
theorem Link.symm (h : Link D I i j) : Link D I j i :=
  fun f a => (h f a).symm
theorem Link.trans (h : Link D I i j) (hk : Link D I j k) : Link D I i k :=
  fun f a => (h f a).trans (hk f a)
theorem Link.mono (h : Link D I i j) (sub : I ⊆ J) : Link D J i j :=
  fun f a => h f fun _ hi _ hj => a _ (sub hi) _ (sub hj)
theorem linked (hi : i ∈ I) (hj : j ∈ I) (e : Contact D i j) : Link D I i j :=
  fun _ f => f _ hi _ hj e

theorem in_own (D : Plane) (hi : i ∈ I) : i ∈ component D I i :=
  mem_filter.mpr ⟨hi,Link.refl D I i⟩

theorem part_sub (h : J ∈ parts D I) : J ⊆ I := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact filter_subset _ _

theorem part_ne (h : J ∈ parts D I) : J.Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,in_own D hi⟩

theorem part_closed (h : J ∈ parts D I) (hi : i ∈ J) (hj : j ∈ I)
    (e : Contact D i j) : j ∈ J := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨v,k⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hj,k.trans (linked v hj e)⟩

theorem part_conn (h : J ∈ parts D I) : Net.Connected (Contact D) J := by
  intro f hf i hi j hj
  obtain ⟨a,ha,e⟩ := mem_image.mp h
  have same (x) (hx : x ∈ J) (y) (hy : y ∈ J) : Link D I x y := by
    rw [←e] at hx hy
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have tr (x) (_ : x ∈ I) (y) (hy : y ∈ I) (c : Contact D x y)
      (hx : x ∈ J ∧ f x) : y ∈ J ∧ f y :=
    let vy := part_closed h hx.1 hy c
    ⟨vy,(hf _ hx.1 _ vy c).mp hx.2⟩
  have eq := same _ hi _ hj (fun x => x ∈ J ∧ f x) (fun x hx y hy c =>
    ⟨tr _ hx _ hy c,tr _ hy _ hx (contact_symm c)⟩)
  simpa only [hi,hj,true_and] using eq

theorem conn_inside (h : J ∈ parts D I) (cn : Net.Connected (Contact D) K)
    (sub : K ⊆ I) (hj : i ∈ J) (hk : i ∈ K) : K ⊆ J := by
  intro x hx
  exact (cn (· ∈ J) (fun _ a _ b e => ⟨fun u => part_closed h u (sub b) e,
    fun u => part_closed h u (sub a) (contact_symm e)⟩) _ hk _ hx).mp hj

theorem part_eq (h : J ∈ parts D I) (g : K ∈ parts D I)
    (hj : i ∈ J) (hk : i ∈ K) : J = K :=
  Subset.antisymm (conn_inside g (part_conn h) (part_sub h) hk hj)
    (conn_inside h (part_conn g) (part_sub g) hj hk)

theorem part_apart (h : J ∈ parts D I) (g : K ∈ parts D I) (n : J ≠ K) :
    Avoid D J K := fun _ hi _ hj c => n (part_eq h g (part_closed h hi (part_sub g hj) c) hj)

theorem parts_cover (D : Plane) (I : IDs) : (parts D I).biUnion id = I := by
  ext i
  constructor
  · intro h
    obtain ⟨J,hj,v⟩ := mem_biUnion.mp h
    exact part_sub hj v
  · intro hi
    exact mem_biUnion.mpr ⟨component D I i,mem_image_of_mem _ hi,in_own D hi⟩

theorem part_larger {A B : IDs} (h : J ∈ parts D A) (sub : A ⊆ B) :
    ∃ K ∈ parts D B, J ⊆ K ∧ (K ⊆ A → J = K) := by
  obtain ⟨i,hi⟩ := part_ne h
  have v := sub (part_sub h hi)
  have g : component D B i ∈ parts D B := mem_image_of_mem _ v
  have inc := conn_inside g (part_conn h) ((part_sub h).trans sub) (in_own D v) hi
  exact ⟨_,g,inc,fun k => Subset.antisymm inc (conn_inside h (part_conn g) k hi (in_own D v))⟩

theorem comp_touches (cn : Net.Connected (Contact D) I) (sub : M ⊆ I) (m : M.Nonempty)
    (h : J ∈ parts D (I \ M)) : ∃ i ∈ J, ∃ j ∈ M, Contact D i j := by
  by_contra n
  have close (x) (hx : x ∈ J) (y) (hy : y ∈ I) (e : Contact D x y) : y ∈ J :=
    part_closed h hx (mem_sdiff.mpr ⟨hy,fun u => n ⟨x,hx,y,u,e⟩⟩) e
  obtain ⟨x,hx⟩ := part_ne h
  obtain ⟨y,hy⟩ := m
  have eq := cn (· ∈ J) (fun a va b vb e =>
    ⟨fun z => close _ z _ vb e,fun z => close _ z _ va (contact_symm e)⟩)
    x (mem_sdiff.mp (part_sub h hx)).1 y (sub hy)
  exact (mem_sdiff.mp (part_sub h (eq.mp hx))).2 hy

theorem parts_islands (σ : Scene D Z) (sub : M ⊆ Z) (inc : I ⊆ Z) (sep : Disjoint M I) :
    Islands D Z M (parts D I) :=
  ⟨σ,sub,fun _ h => (part_sub h).trans inc,
    fun _ h => Disjoint.mono_right (part_sub h) sep,
    fun _ h => part_ne h,fun _ h => part_conn h,fun _ h _ g => part_apart h g⟩

end Faces
