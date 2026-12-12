module

public import Layer.States

@[expose] public section

/-! A comparison induces a partition into layer labels and disjoint
cavity contents. The plan is only a proof witness, never an input to
the enumeration. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


abbrev Hole := Bag × Set Cell

structure Plan (A : Instance) (s : State) (I : IDs) where
  forest : Forest
  child : Bag → Set Cell → State
  legal : A.admissible s I
  valid : Faces.Valid A.plane (layer A.plane I) A.t forest
  rule : Replacements A.plane I s A.t forest child
  live : ∀ B ∈ forest, ∀ E, Cavity A.plane B.tuple E → child B E ∈ A.states

theorem plan_exists (hs : s ∈ A.states) (hi : A.admissible s I)
    {rank : ℕ → ℕ} (hr : Net.Ranking (Contact A.plane) I rank A.t) :
    Nonempty (Plan A s I) := by
  have sub := layer_subset A.plane I
  obtain ⟨F,v⟩ := bagTheorem A.plane _ rank A.t
    (fun i h => (allows_of_sub hi.1 _ (sub h)).1) (packed_mono hi.2 sub)
    (layer_exposed _ _) (rank_restrict hr sub)
  obtain ⟨f,x,y⟩ := finite_children hs hi v
  exact ⟨⟨F,f,hi,v,x,y⟩⟩

def holes (D : Plane) (F : Forest) : Finset Hole :=
  F.biUnion fun B => (chambers D B.tuple).image (Prod.mk B)

theorem mem_holes {z : Hole} : z ∈ holes D F ↔ z.1 ∈ F ∧ Cavity D z.1.tuple z.2 := by
  obtain ⟨B,E⟩ := z
  simp only [holes,mem_biUnion,mem_image,Prod.mk.injEq,mem_chambers]
  constructor
  · rintro ⟨C,hc,G,g,e,d⟩
    subst C G
    exact ⟨hc,g⟩
  · rintro ⟨h,e⟩
    exact ⟨B,h,E,e,rfl,rfl⟩

theorem hole_sum {α : Type*} [AddCommMonoid α] (D : Plane) (F : Forest) (f : Hole → α) :
    ∑ z ∈ holes D F, f z =
      ∑ B ∈ F, ∑ E ∈ chambers D B.tuple, f (B,E) := by
  have dis : (↑F : Set Bag).PairwiseDisjoint
      (fun B => (chambers D B.tuple).image (Prod.mk B)) := by
    intro B _ C _ ne
    apply disjoint_left.mpr
    intro z b c
    obtain ⟨E,_,rfl⟩ := mem_image.mp b
    obtain ⟨G,_,e⟩ := mem_image.mp c
    exact ne (Prod.mk.inj e.symm).1
  rw [holes,sum_biUnion dis]
  apply sum_congr rfl
  intro B hb
  exact sum_image fun a _ b _ eq => (Prod.mk.inj eq).2

namespace Plan
variable (P : Plan A s I) {z z' : Hole}

def slots := holes A.plane P.forest

def state (z : Hole) := P.child z.1 z.2

def residents (_P : Plan A s I) (z : Hole) := I.filter fun i => Inside A.plane i z.2

include P

theorem exposed_pack : Packed A.plane (layer A.plane I) :=
  packed_mono P.legal.2 (layer_subset ..)

theorem exposed_allowed : layer A.plane I ⊆ A.allowed s :=
  (layer_subset ..).trans P.legal.1

theorem core_sub (h : B ∈ P.forest) : B.core ⊆ layer A.plane I :=
  fun _ hi => (P.valid.covers _).2 ⟨B,h,hi⟩

theorem tuple_sub (h : B ∈ P.forest) : B.tuple ⊆ layer A.plane I :=
  (P.valid.body _ h).2.2.2.1

theorem eligible (h : x ∈ layer A.plane I) : Eligible A.plane x :=
  (allows_of_sub P.exposed_allowed _ h).1

theorem exposed_sum (w : Profits) (q : Bool) :
    total w q (layer A.plane I) = ∑ B ∈ P.forest, total w q B.core := by
  have cover : P.forest.biUnion Bag.core = layer A.plane I := by
    ext i
    exact mem_biUnion.trans (P.valid.covers i).symm
  have dis : (↑P.forest : Set Bag).PairwiseDisjoint Bag.core := by
    intro B b C c ne
    exact disjoint_left.mpr fun _ v k => ne (P.valid.unique _ b _ c _ v k)
  rw [←cover,total_biUnion _ _ dis]

theorem hole_info (hz : z ∈ P.slots) : z.1 ∈ P.forest ∧ Cavity A.plane z.1.tuple z.2 :=
  mem_holes.mp hz

theorem hole_cavity (hz : z ∈ P.slots) : Cavity A.plane (layer A.plane I) z.2 :=
  (P.valid.cavities _).2 ⟨_,(P.hole_info hz).1,(P.hole_info hz).2⟩

theorem hole_ne (hz : z ∈ P.slots) (hk : z' ∈ P.slots) (ne : z ≠ z') : z.2 ≠ z'.2 := by
  intro eq
  obtain ⟨p,hp⟩ := (P.hole_cavity hz).nonempty
  have k : p ∈ z'.2 := eq ▸ hp
  obtain ⟨b,v⟩ := P.hole_info hz
  obtain ⟨c,w⟩ := P.hole_info hk
  exact ne (Prod.ext (P.valid.separated _ b _ c _ _ v w _ hp _ k (Near.refl _)) eq)

theorem info (hz : z ∈ P.slots) : P.state z ∈ A.states ∧
    (P.state z).outside = z.1.tuple ∧ (P.state z).region = z.2 ∧ z.2 ⊂ s.region := by
  obtain ⟨m,v⟩ := P.hole_info hz
  exact ⟨P.live _ m _ v,(P.rule.states _ m _ v).2⟩

theorem earlier (hz : z ∈ P.slots) : A.level (P.state z) < A.level s := by
  obtain ⟨m,_,e,l⟩ := P.info hz
  exact level_lt m (by rw [e]; exact l)

theorem residents_sub (z : Hole) : P.residents z ⊆ I := filter_subset _ _

theorem original (hz : z ∈ P.slots) : A.admissible (P.state z) (P.residents z) := by
  obtain ⟨m,v⟩ := P.hole_info hz
  refine ⟨?_,packed_mono P.legal.2 (P.residents_sub z)⟩
  intro i hi
  obtain ⟨ii,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨allowed_sub _ _ (P.legal.1 ii),P.rule.original _ m _ v _ ii h⟩

theorem disjoint_layer (hz : z ∈ P.slots) : Disjoint (layer A.plane I) (P.residents z) := by
  apply disjoint_left.mpr
  intro i hi k
  obtain ⟨p,hp⟩ := block_exists (P.eligible hi)
  exact (P.hole_cavity hz).free ((mem_filter.mp k).2 _ hp) _ hi hp

theorem disjoint_residents : (↑P.slots : Set Hole).PairwiseDisjoint P.residents := by
  intro z hz k hk ne
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨p,hp⟩ := block_exists (allows_of_sub P.legal.1 i (P.residents_sub z hi)).1
  exact P.hole_ne hz hk ne ((P.hole_cavity hz).eq (P.hole_cavity hk)
    ((mem_filter.mp hi).2 _ hp) ((mem_filter.mp hj).2 _ hp))

theorem partition : layer A.plane I ∪ P.slots.biUnion P.residents = I := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with m|m
    · exact layer_subset _ _ m
    obtain ⟨z,_,h⟩ := mem_biUnion.mp m
    exact P.residents_sub _ h
  · intro hi
    by_cases h : i ∈ layer A.plane I
    · exact mem_union_left _ h
    obtain ⟨E,e,r⟩ := P.rule.covered i hi h
    obtain ⟨B,hb,k⟩ := (P.valid.cavities _).1 e
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨(B,E),mem_holes.mpr ⟨hb,k⟩,mem_filter.mpr ⟨hi,r⟩⟩)

theorem total_partition (w : Profits) (q : Bool) :
    total w q I = total w q (layer A.plane I) + ∑ z ∈ P.slots, total w q (P.residents z) := by
  have sep : Disjoint (layer A.plane I) (P.slots.biUnion P.residents) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨z,hz,m⟩ := mem_biUnion.mp hj
    exact disjoint_left.mp (P.disjoint_layer hz) hi m
  exact (congrArg (total w q) P.partition.symm).trans
    ((total_union w q sep).trans (congrArg _ (total_biUnion w q P.disjoint_residents)))

end Plan
end Layer
