module

public import Short.Problem
public import Layer.Retain

@[expose] public section

/-!
# Operations on lists of packings

During the recursion feasibility refers to the actual rectangular intervals.
Only the exterior interface converts it to the layer solver's coordinates.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short

variable {B : Problem} {D : PackingGrid.Plane} {U V W I J X Y : Ids}
  {rank : Span → ℕ} {a : ℝ} {L M : Finset Ids}

def Pack (B : Problem) (I : Ids) :=
  ∀ i ∈ I, ∀ j ∈ I, (B.rect i).meets (B.rect j) → i = j

def Separate (B : Problem) (V W : Ids) :=
  ∀ i ∈ V, ∀ j ∈ W, ¬ (B.rect i).meets (B.rect j)

def Legal (B : Problem) (V : Ids) (L : Finset Ids) : Prop :=
  ∀ I ∈ L, I ⊆ V ∧ Pack B I

theorem swap_meet {A C : Box} (e : A.meets C) : C.meets A := by
  obtain ⟨x,y,h,g⟩ := e
  exact ⟨x,y,g,h⟩

theorem Valid.pack (b : Valid B D U rank) (h : I ⊆ U) :
    Pack B I ↔ PackingGrid.Packed D I := by
  constructor
  · intro hp i hi j hj ne m
    exact ne (hp i hi j hj ((b.same i (h hi) j (h hj)).mpr m))
  intro hp i hi j hj e
  exact by_contra fun ne => hp i hi j hj ne ((b.same i (h hi) j (h hj)).mp e)

theorem Pack.mono (p : Pack B V) (s : I ⊆ V) : Pack B I :=
  fun i hi j hj => p i (s hi) j (s hj)

theorem Separate.small (p : Separate B V W) (s : I ⊆ V) (t : J ⊆ W) :
    Separate B I J := fun i hi j hj => p i (s hi) j (t hj)

theorem Separate.disjoint (p : Separate B V W) : Disjoint V W :=
  disjoint_left.mpr fun i hi hj => p i hi i hj (meetSelf _)

theorem Separate.packed (h : Separate B I J) (p : Pack B I) (q : Pack B J) :
    Pack B (I ∪ J) := by
  intro i hi j hj e
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact p i hi j hj e
  · exact (h i hi j hj e).elim
  · exact (h j hj i hi (swap_meet e)).elim
  exact q i hi j hj e

theorem pack_small (B : Problem) (size : I.card ≤ 1) : Pack B I :=
  fun _ hi _ hj _ => card_le_one.mp size _ hi _ hj

theorem legal_retain (h : Legal B V L) : Legal B V (Layer.retain B.w L) :=
  fun i hi => h i (Layer.retain_subset _ _ hi)

theorem pass_retain (h : ∃ Y ∈ L, Layer.preserves B.w a I Y) :
    ∃ Y ∈ Layer.retain B.w L, Layer.preserves B.w a I Y := by
  obtain ⟨Y,hy,ord,prot⟩ := h
  obtain ⟨Z,hz,eq⟩ := Layer.retain_total B.w hy
  exact ⟨Z,hz,by unfold Layer.preserves; rw [eq false,eq true]; exact ⟨ord,prot⟩⟩

theorem total_add (w : Layer.Profits) (c : Bool) (h : Disjoint I J) :
    Layer.total w c (I ∪ J) = Layer.total w c I + Layer.total w c J := sum_union h

theorem total_sub (w : Layer.Profits) (c : Bool) (h : I ⊆ J) :
    Layer.total w c I ≤ Layer.total w c J := sum_le_sum_of_subset h

theorem sum_preserves (w : Layer.Profits) (h : Layer.preserves w a I X)
    (g : Layer.preserves w a J Y) (d : Disjoint I J) (e : Disjoint X Y) :
    Layer.preserves w a (I ∪ J) (X ∪ Y) := by
  unfold Layer.preserves
  rw [total_add _ _ d,total_add _ _ e,total_add _ _ d,total_add _ _ e,
    Nat.cast_add,Nat.cast_add,mul_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

/-- Remove labels contributing zero to both totals. -/
def live (B : Problem) (V : Ids) :=
  V.filter fun i => 0 < B.w false i ∨ 0 < B.w true i

theorem live_sub (B : Problem) (V : Ids) : live B V ⊆ V := filter_subset _ _

theorem live_mono (B : Problem) (h : I ⊆ V) : live B I ⊆ live B V :=
  filter_subset_filter _ h

theorem total_live (B : Problem) (I : Ids) (c : Bool) :
    Layer.total B.w c (live B I) = Layer.total B.w c I := by
  apply sum_subset (live_sub _ _)
  intro i hi hn
  have nz : ¬ (0 < B.w false i ∨ 0 < B.w true i) :=
    fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  cases c <;> omega

theorem Valid.positive (b : Valid B D U rank) (h : V ⊆ live B U) :
    ∀ i ∈ V \ B.prot, 0 < B.w false i := by
  intro i hi
  obtain ⟨hv,hp⟩ := mem_sdiff.mp hi
  obtain ⟨hu,pos⟩ := mem_filter.mp (h hv)
  have zero := (b.weights i hu).2 hp
  omega

end Short
