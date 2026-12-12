module

public import Layer.Costs

@[expose] public section

/-! A concrete finite cache formulation of the recurrence. Each state is
evaluated once, using only table lookups for earlier states. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


abbrev Memory := Finset (State × Finset IDs)

def fetch (M : Memory) (s : State) : Finset IDs :=
  (M.filter (fun r => r.1 = s)).biUnion Prod.snd

def Instance.stage (A : Instance) (k : ℕ) : Finset State :=
  A.states.filter fun s => A.level s = k

/-- One occurrence of the preceding finite table. All states computed
in a single stage use that same table. -/
def Instance.memory (A : Instance) (f : Solver) : ℕ → Memory
  | 0 => ∅
  | k+1 =>
      let earlier := A.memory f k
      earlier ∪ (A.stage k).image fun s => (s,A.update f (fetch earlier) s)

def cached (A : Instance) (f : Solver) :=
  fetch (A.memory f (A.states.card+1)) outer

theorem fetch_update (M : Memory) (T : Finset State) (v : State → Finset IDs) (s : State) :
    fetch (M ∪ T.image (fun c => (c,v c))) s =
      fetch M s ∪ (if s ∈ T then v s else ∅) := by
  ext I
  have eq : I ∈ (if s ∈ T then v s else ∅) ↔ s ∈ T ∧ I ∈ v s := by
    by_cases hs : s ∈ T <;> simp [hs]
  rw [mem_union,eq]
  constructor
  · intro h
    obtain ⟨⟨c,L⟩,k,u⟩ := mem_biUnion.mp h
    obtain ⟨p,e⟩ := mem_filter.mp k
    change c = s at e
    subst c
    rcases mem_union.mp p with old|new
    · exact Or.inl (mem_biUnion.mpr ⟨(s,L),mem_filter.mpr ⟨old,rfl⟩,u⟩)
    obtain ⟨z,m,ez⟩ := mem_image.mp new
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ez
    exact Or.inr ⟨m,u⟩
  · rintro (k|⟨m,u⟩)
    · obtain ⟨p,h,u⟩ := mem_biUnion.mp k
      obtain ⟨v,e⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_union_left _ v,e⟩,u⟩
    · exact mem_biUnion.mpr ⟨(s,v s),mem_filter.mpr
        ⟨mem_union_right _ (mem_image_of_mem _ m),rfl⟩,u⟩

theorem not_yet (k : ℕ) (h : k ≤ A.level s) : A.entries f k s = ∅ := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have ne : A.level s ≠ n := by omega
    simpa only [Instance.entries,ne,and_false,ite_false] using ih (by omega)

theorem fetch_memory (A : Instance) (f : Solver) (k : ℕ) :
    fetch (A.memory f k) = A.entries f k := by
  induction k with
  | zero => funext s; simp [fetch,Instance.memory,Instance.entries]
  | succ n ih =>
    funext s
    rw [Instance.memory,Instance.entries]
    dsimp only
    rw [fetch_update,ih]
    by_cases hs : s ∈ A.stage n
    · rw [ite_eq_left hs,ite_eq_left (mem_filter.mp hs),not_yet _ (mem_filter.mp hs).2.ge,empty_union]
    · rw [ite_eq_right hs,ite_eq_right (fun z => hs (mem_filter.mpr z)),union_empty]

theorem cached_eq (D : Plane) (U : IDs) (w : Profits) (g J t : ℕ) (f : Solver) :
    cached ⟨D,U,w,g,J,t⟩ f = compute D U w g J t f := by
  unfold cached
  rw [fetch_memory]
  rfl

theorem memory_form (A : Instance) (f : Solver) (k : ℕ) :
    A.memory f k = (A.states.filter fun s => A.level s < k).image
      fun s => (s,A.update f (A.entries f (A.level s)) s) := by
  induction k with
  | zero => simp [Instance.memory]
  | succ n ih =>
    rw [Instance.memory]
    rw [fetch_memory,ih]
    ext z
    simp only [mem_union,mem_image,mem_filter,Instance.stage]
    constructor
    · rintro (⟨s,⟨m,h⟩,eq⟩|⟨s,⟨m,h⟩,eq⟩)
      · exact ⟨s,⟨m,Nat.lt_succ_of_lt h⟩,eq⟩
      · exact ⟨s,⟨m,h.trans_lt (Nat.lt_succ_self _)⟩,by rw [h]; exact eq⟩
    · rintro ⟨s,⟨m,h⟩,eq⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|e
      · exact Or.inl ⟨s,⟨m,l⟩,eq⟩
      · exact Or.inr ⟨s,⟨m,e⟩,by rw [e] at eq; exact eq⟩

theorem memory_card (A : Instance) (f : Solver) (k : ℕ) :
    (A.memory f k).card ≤ stateBound A.input.card A.t := by
  rw [memory_form]
  exact card_image_le.trans ((card_filter_le _ _).trans (states_card _))

theorem memory_correct {k : ℕ} {L : Finset IDs} (v : (s,L) ∈ A.memory f k) :
    s ∈ A.states ∧ A.level s < k ∧ L = A.update f (A.entries f (A.level s)) s := by
  rw [memory_form] at v
  obtain ⟨c,m,e⟩ := mem_image.mp v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨(mem_filter.mp m).1,(mem_filter.mp m).2,rfl⟩

end Layer
