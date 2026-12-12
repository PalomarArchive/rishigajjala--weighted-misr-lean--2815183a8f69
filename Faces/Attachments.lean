module

public import Faces.Four
public import Faces.Size
public import Faces.Split

@[expose] public section

/-! Counting corner contacts, multiple side contacts, and cavities
incident to a corner. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {M Z : IDs} {s t : Side} {U : Finset IDs}

/-- Join an outside family to a group along a port of size at most one. -/
theorem Split.at_port (h : Disjoint I J) (hk : K ⊆ I) (card : K.card ≤ 1)
    (apart : ∀ i ∈ I, i ∉ K → ∀ j ∈ J, ¬Contact D i j) : Split D I (J ∪ K) := by
  have shared (i) (hi : i ∈ I) (v : i ∈ J ∪ K) : i ∈ K :=
    (mem_union.mp v).resolve_left (disjoint_left.mp h hi)
  refine ⟨fun _ hi u _ hj v => card_le_one.mp card _ (shared _ hi u) _ (shared _ hj v),?_⟩
  intro i hi hu j hj hv
  exact apart _ hi (fun k => hu (mem_union_right _ k)) _
    ((mem_union.mp hj).resolve_right (fun e => hv (hk e)))

def cornerZone (D : Plane) (i : ℕ) : Finset Cell := (corners D i).biUnion around

theorem zone_card (D : Plane) (i : ℕ) : (cornerZone D i).card ≤ 16 :=
  (card_cover (fun p _ => around_card p)).trans (Nat.mul_le_mul_right _ (corners_card D i))

theorem in_zone {v : Cell} (h : Corner D i v) (k : Incident p v) : p ∈ cornerZone D i :=
  mem_biUnion.mpr ⟨v,(corner_mem ..).2 h,k.around⟩

theorem Islands.distinct_vertex (σ : Islands D Z M U) (hi : I ∈ U) (hj : J ∈ U)
    (vi : HasVertex D I p) (vj : HasVertex D J p) : I = J := by
  obtain ⟨x,hx,vx⟩ := vi
  obtain ⟨y,hy,vy⟩ := vj
  by_contra n
  exact σ.apart _ hi _ hj n _ hx _ hy (vx.contact vy)

theorem Islands.distinct_wrap (σ : Islands D Z M U) (hi : I ∈ U) (hj : J ∈ U)
    (ha : i ∈ M) (e : Cavity D (I ∪ {i}) E) (g : Cavity D (J ∪ {i}) G)
    (ep : p ∈ E) (gp : p ∈ G) : I = J := by
  by_contra ne
  have sp : Split D (I ∪ {i}) (J ∪ {i}) := by
    apply Split.at_port _ subset_union_right (by simp)
    · intro x hx n y hy
      exact σ.apart _ hi _ hj ne _ ((mem_union.mp hx).resolve_right n) _ hy
    · exact disjoint_union_left.mpr ⟨σ.disjoint hi hj ne,disjoint_singleton_left.mpr
        (disjoint_left.mp (σ.sep _ hj) ha)⟩
  have inside : I ∪ {i} ∪ (J ∪ {i}) ⊆ Z :=
    union_subset (union_subset (σ.sub _ hi) (singleton_subset_iff.mpr (σ.marked ha)))
      (union_subset (σ.sub _ hj) (singleton_subset_iff.mpr (σ.marked ha)))
  have sig := σ.scene.mono inside
  exact (sp.pieces sig.eligible sig.packed sig.exposed).sep E G e g p ep p gp (Near.refl _)

theorem four_in_order {α : Type*} (S : Finset α) (f : α → ℤ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) (h : 3 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, f a < f b ∧ f b < f c ∧ f c < f d := by
  have pick (T : Finset α) (sub : T ⊆ S) (pos : 0 < T.card) :
      ∃ x ∈ T, ∀ y ∈ T.erase x, f x < f y := by
    obtain ⟨x,hx,hm⟩ := exists_min_image T f (card_pos.mp pos)
    refine ⟨x,hx,?_⟩
    intro y hy
    have yy := (mem_erase.mp hy).2
    exact lt_of_le_of_ne (hm y yy) fun eq =>
      (mem_erase.mp hy).1 (inj _ (sub yy) _ (sub hx) eq.symm)
  obtain ⟨a,ha,ab⟩ := pick S Subset.rfl (by omega)
  have ea := card_erase_of_mem ha
  obtain ⟨b,hb,bc⟩ := pick (S.erase a) (erase_subset ..) (by omega)
  have eb := card_erase_of_mem hb
  have sub1 := erase_subset a S
  have sub2 := (erase_subset b (S.erase a)).trans sub1
  obtain ⟨c,hc,cd⟩ := pick ((S.erase a).erase b) sub2 (by omega)
  have ec := card_erase_of_mem hc
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < (((S.erase a).erase b).erase c).card by omega)
  exact ⟨a,ha,b,sub1 hb,c,sub2 hc,d,sub2 (mem_of_mem_erase hd),ab _ hb,bc _ hc,cd _ hd⟩

def pairSet (D : Plane) (M : IDs) (U : Finset IDs) (s t : Side) : Finset IDs :=
  U.filter fun I => s ≠ t ∧ ClearCorners D M I ∧ Visits D I s ∧ Visits D I t

theorem Islands.pair_card (σ : Islands D Z M U) (hs : s.1 ∈ M) (ht : t.1 ∈ M) :
    (pairSet D M U s t).card ≤ 3 := by
  let W := pairSet D M U s t
  have info (I) (hi : I ∈ W) :
      I ∈ U ∧ s ≠ t ∧ ClearCorners D M I ∧ Visits D I s ∧ Visits D I t :=
    mem_filter.mp hi
  let f (I : IDs) : ℤ := if h : I ∈ W then ((info _ h).2.2.2.1).choose else 0
  have land (I) (hi : I ∈ W) : Land D I s (f I) := by
    simp only [f,dite_eq_left hi]
    exact ((info _ hi).2.2.2.1).choose_spec
  have inj (I) (hi : I ∈ W) (J) (hj : J ∈ W) (eq : f I = f J) : I = J :=
    σ.distinct_vertex (info _ hi).1 (info _ hj).1 (land _ hi).vertex
      (by rw [eq]; exact (land _ hj).vertex)
  by_contra! bad
  obtain ⟨A,a,B,b,C,c,H,h,l,m,n⟩ := four_in_order W f inj bad
  have ha := info _ a
  have hb := info _ b
  have hc := info _ c
  have hh := info _ h
  exact σ.no_four hs ht ha.2.1 ha.1 hb.1 hc.1 hh.1 (land _ a) (land _ b) (land _ c)
    (land _ h) hb.2.2.1 hh.2.2.1 ha.2.2.2.2 hc.2.2.2.2 l m n
    (fun eq => l.ne (congrArg f eq.symm)) (fun eq => m.ne (congrArg f eq))
    (fun eq => ((l.trans m).trans n).ne (congrArg f eq.symm))
    (fun eq => n.ne (congrArg f eq.symm))

def cornerSet (D : Plane) (M : IDs) (U : Finset IDs) : Finset IDs :=
  M.biUnion fun i => (corners D i).biUnion fun v => U.filter fun I => HasVertex D I v

def wrapSet (D : Plane) (M : IDs) (U : Finset IDs) : Finset IDs :=
  M.biUnion fun i => (cornerZone D i).biUnion fun p =>
    U.filter fun I => ∃ E, Cavity D (I ∪ {i}) E ∧ p ∈ E

def allSides (M : IDs) : Finset Side := M ×ˢ univ

def multiSet (D : Plane) (M : IDs) (U : Finset IDs) : Finset IDs :=
  (allSides M).biUnion fun s => (allSides M).biUnion fun t => pairSet D M U s t

def exceptions (D : Plane) (M : IDs) (U : Finset IDs) : Finset IDs :=
  cornerSet D M U ∪ wrapSet D M U ∪ multiSet D M U

theorem Islands.corner_card (σ : Islands D Z M U) : (cornerSet D M U).card ≤ M.card * 4 := by
  apply card_cover
  intro i hi
  apply le_trans (b := (corners D i).card * 1)
  · apply card_cover
    intro p hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xx,vx⟩ := mem_filter.mp hx
    obtain ⟨yy,vy⟩ := mem_filter.mp hy
    exact σ.distinct_vertex xx yy vx vy
  · rw [Nat.mul_one]
    exact corners_card _ _

theorem Islands.wrap_card (σ : Islands D Z M U) : (wrapSet D M U).card ≤ M.card * 16 := by
  apply card_cover
  intro i hi
  apply le_trans (b := (cornerZone D i).card * 1)
  · apply card_cover
    intro p hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xx,E,e,vx⟩ := mem_filter.mp hx
    obtain ⟨yy,G,g,vy⟩ := mem_filter.mp hy
    exact σ.distinct_wrap xx yy hi e g vx vy
  · rw [Nat.mul_one]
    exact zone_card _ _

theorem Islands.multi_card (σ : Islands D Z M U) :
    (multiSet D M U).card ≤ M.card * 4 * (M.card * 4 * 3) := by
  have count : (allSides M).card = M.card * 4 := by
    simp [allSides,Direction,Fintype.card_prod]
  rw [← count]
  apply card_cover
  intro s hs
  apply card_cover
  intro t ht
  exact σ.pair_card (mem_product.mp hs).1 (mem_product.mp ht).1

theorem Islands.exception_card (σ : Islands D Z M U) :
    (exceptions D M U).card ≤ M.card * 4 + M.card * 16 + M.card * 4 * (M.card * 4 * 3) :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add σ.corner_card σ.wrap_card)) σ.multi_card)

end Faces
