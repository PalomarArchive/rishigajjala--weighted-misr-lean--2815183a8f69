module

public import Small.Core

@[expose] public section

/-!
# Computing components of the surviving list

Grow the reachable set from each seed for as many rounds as there are
labels. Equal components are deduplicated before the recursive calls.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

def meets (B : Problem) (i j : ℕ) := (B.rect i).meets (B.rect j)

def grow (B : Problem) (V A : Ids) : Ids := V.filter fun i => ∃ j ∈ A, meets B i j

def reach (B : Problem) (V : Ids) (i : ℕ) : ℕ → Ids
  | 0 => {i}
  | n+1 => grow B V (reach B V i n)

def components (B : Problem) (V : Ids) : List Ids :=
  (V.image fun i => reach B V i V.card).toList

variable {B : Problem} {V C E : Ids} {i j : ℕ}

theorem components_length (B : Problem) (V : Ids) : (components B V).length ≤ V.card := by
  rw [components,length_toList]
  exact card_image_le

private theorem reach_sub (B : Problem) (hi : i ∈ V) (n : ℕ) : reach B V i n ⊆ V := by
  cases n with
  | zero => exact singleton_subset_iff.mpr hi
  | succ => exact filter_subset _ _

private theorem reach_inc (B : Problem) (hi : i ∈ V) (n : ℕ) :
    reach B V i n ⊆ reach B V i (n+1) :=
  fun j hj => mem_filter.mpr ⟨reach_sub B hi n hj,j,hj,Bands.meetSelf _⟩

private theorem reach_fixed (B : Problem) (hi : i ∈ V) :
    reach B V i V.card = grow B V (reach B V i V.card) := by
  have all : ∀ n, reach B V i n = reach B V i (n+1) ∨ n < (reach B V i n).card := by
    intro n
    induction n with
    | zero => right; simp [reach]
    | succ n ih =>
      rcases ih with eq | size
      · exact .inl (congrArg (grow B V) eq)
      by_cases eq : reach B V i n = reach B V i (n+1)
      · exact .inl (congrArg (grow B V) eq)
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨reach_inc B hi n,eq⟩)
      right
      omega
  exact (all V.card).resolve_right (not_lt_of_ge (card_le_card (reach_sub B hi _)))

private theorem reach_connected (B : Problem) (hi : i ∈ V) (n : ℕ) :
    Net.Connected (meets B) (reach B V i n) := by
  induction n with
  | zero =>
    intro f _ x hx y hy
    rw [reach,mem_singleton] at hx hy
    rw [hx,hy]
  | succ n ih =>
    intro f edge x hx y hy
    obtain ⟨u,hu,xu⟩ := (mem_filter.mp hx).2
    obtain ⟨v,hv,yv⟩ := (mem_filter.mp hy).2
    have inc := reach_inc B hi n
    have uv := ih f (fun a ha b hb => edge a (inc ha) b (inc hb)) u hu v hv
    exact (edge x hx u (inc hu) xu).trans (uv.trans (edge y hy v (inc hv) yv).symm)

structure Component (B : Problem) (V C : Ids) : Prop where
  sub : C ⊆ V
  connected : Net.Connected (meets B) C
  closed : ∀ i ∈ V, ∀ j ∈ C, meets B i j → i ∈ C

theorem component (h : C ∈ components B V) : Component B V C := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_toList.mp h)
  refine ⟨reach_sub B hi _,reach_connected B hi _,?_⟩
  intro x hx y hy e
  rw [reach_fixed B hi]
  exact mem_filter.mpr ⟨hx,y,hy,e⟩

private theorem Component.inside (c : Component B V C) (e : Component B V E)
    (hi : i ∈ C) (hj : j ∈ E) (m : meets B i j) : C ⊆ E := by
  have closed : ∀ x ∈ C, ∀ y ∈ C, meets B x y → (x ∈ E ↔ y ∈ E) := by
    intro x hx y hy adj
    exact ⟨fun u => e.closed y (c.sub hy) x u (swap_meet adj),
      fun v => e.closed x (c.sub hx) y v adj⟩
  intro x hx
  exact (c.connected (· ∈ E) closed i hi x hx).mp (e.closed i (c.sub hi) j hj m)

theorem components_apart (B : Problem) (V : Ids) :
    (components B V).Pairwise (Separate B) := by
  apply List.Nodup.pairwise_of_forall_ne (nodup_toList _)
  intro C hc E he ne i hi j hj m
  have c := component hc
  have e := component he
  exact ne (Subset.antisymm (c.inside e hi hj m) (e.inside c hj hi (swap_meet m)))

def cover (L : List Ids) : Ids := L.toFinset.biUnion id

theorem mem_cover {L : List Ids} : i ∈ cover L ↔ ∃ T ∈ L, i ∈ T := by
  simp only [cover,mem_biUnion,List.mem_toFinset,id]

theorem cover_nil : cover [] = ∅ := by simp [cover]

theorem cover_cons (C : Ids) (L : List Ids) : cover (C :: L) = C ∪ cover L := by
  ext i
  simp [mem_cover]

theorem cover_components (B : Problem) (V : Ids) : cover (components B V) = V := by
  ext i
  constructor
  · intro h
    obtain ⟨C,hc,hi⟩ := mem_cover.mp h
    exact (component hc).sub hi
  intro hi
  have seed : ∀ n, i ∈ reach B V i n := by
    intro n
    induction n with
    | zero => exact mem_singleton_self _
    | succ n ih => exact reach_inc B hi n ih
  exact mem_cover.mpr ⟨reach B V i V.card,mem_toList.mpr
    (mem_image_of_mem (fun j => reach B V j V.card) hi),seed _⟩

end Short
