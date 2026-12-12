module

public import Layer.Growth
public import Layer.Retain

@[expose] public section

/-! The prescribed winner step is a representative run. Each represented
bag contributes only its actual labels, so simultaneous replacement
preserves the sum over the assigned records. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

variable {T : Table b} {S : IDs}

theorem winner_spec (T : Table b) (S : IDs) (z : Table.Codes b S.card)
    (hz : z ∈ T.pool.image (T.code S)) :
    winner T S z ∈ T.pool ∧ T.code S (winner T S z) = z ∧
      ∀ i ∈ T.pool, T.code S i = z → T.limit i ≤ T.limit (winner T S z) := by
  let fiber := T.pool.filter fun i => T.code S i = z
  obtain ⟨x,hx,e⟩ := mem_image.mp hz
  have h : fiber.Nonempty := ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  obtain ⟨p,v⟩ := (exists_max_image fiber T.limit h).choose_spec
  obtain ⟨a,c⟩ := mem_filter.mp p
  unfold winner
  unfold fiber at h
  simp only [dite_eq_left h]
  exact ⟨a,c,fun i hi q => v _ (mem_filter.mpr ⟨hi,q⟩)⟩

theorem winner_sub (T : Table b) (S : IDs) : winners T S ⊆ T.pool := by
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact (winner_spec T S z hz).1

theorem winner_covers (T : Table b) (S : IDs) (m : i ∈ T.pool) :
    ∃ j ∈ winners T S, T.Represents S i j := by
  have hz := mem_image_of_mem (T.code S) m
  obtain ⟨p,e,q⟩ := winner_spec T S _ hz
  refine ⟨_,mem_image_of_mem _ hz,⟨p,congrArg Prod.fst e⟩,q _ m rfl,?_⟩
  intro k d
  exact (congrArg (fun c => (c.2 k d).val) e).symm

theorem winner_step (v : T.Valid g) (h : S ⊆ T.allowed) :
    T.Step g S (S ∪ (winners T S).biUnion T.labels) := by
  refine ⟨subset_union_left,?_,?_,?_⟩
  · apply union_subset h
    intro i hi
    obtain ⟨r,hr,k⟩ := mem_biUnion.mp hi
    exact v.allowedLabel r (winner_sub _ _ hr) k
  · have c := card_biUnion_le_card_mul (winners T S) T.labels ((2*(g+1))^2)
      (fun r hr => packing_size _ _ v.grid (v.eligible _ (winner_sub _ _ hr))
        (v.packing _ (winner_sub _ _ hr)))
    have d := card_image_le (f := winner T S) (s := T.pool.image (T.code S))
    exact (card_union_le _ _).trans (Nat.add_le_add_left
      (c.trans (Nat.mul_le_mul_right _ (d.trans (T.count_codes S)))) _)
  · intro i hi
    obtain ⟨j,hj,e⟩ := winner_covers T S hi
    exact ⟨j,e,fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩)⟩

theorem listed_run (v : T.Valid g) (t : ℕ) : T.Run g t (listed T) := by
  have sub (i) : listed T i ⊆ T.allowed := by
    induction i with
    | zero => exact empty_subset _
    | succ i ih => exact (winner_step v ih).legal
  exact ⟨rfl,fun i _ => winner_step v (sub i)⟩

theorem short_size (a : A.OK) (prev : Cache) (s : State) (X : IDs) :
    (A.short prev s X).card ≤ listBound A.g A.J A.t := by
  have v := library_valid a prev s X
  exact ((representatives _ _ A.t v).2 _ (listed_run v _) |>.1).trans
    (library_size a prev s X _)

theorem short_sub (a : A.OK) (prev : Cache) (s : State) (X : IDs) :
    A.short prev s X ⊆ A.available s X := by
  have v := library_valid a prev s X
  exact ((representatives _ _ A.t v).2 _ (listed_run v _)).2.1

theorem offer_eq (a : A.OK) (f : Solver) (prev : Cache) (s : State) (X : IDs) :
    A.offer f prev s X = (f (A.short prev s X)).image fun I => X ∪ I :=
  ite_eq_left ⟨(short_sub a prev s X).trans (available_sub ..),short_size a prev s X⟩

theorem short_witness (a : A.OK) (el : ∀ i ∈ I, Eligible A.plane i)
    (hp : Packed A.plane I) (vf : Faces.Valid A.plane I A.t F)
    {pick : Bag → Record A.width} (v : Assigned (A.records prev s X) F pick) :
    ∃ Y ⊆ A.short prev s X, Packed A.plane Y ∧
      ∀ q, total A.profit q Y = ∑ B ∈ F, total A.profit q (pick B).labels := by
  let R := A.records prev s X
  let T := A.library prev s X
  let rep := address R pick
  have ok : T.Valid A.g := library_valid a prev s X
  have real : Realized T F rep := v.realized fun _ h => (mem_filter.mp h).2
  obtain ⟨tier,lt⟩ := layoutTheorem T A.g _ _ _ _ ok el hp vf real
  obtain ⟨Y,sub,pack,eq⟩ :=
    ((representatives T _ A.t ok).2 _ (listed_run ok _)).2.2 _ _ lt
  refine ⟨Y,sub,pack,?_⟩
  intro q
  refine (eq q).trans ?_
  rw [sum_image (real.inj vf)]
  apply sum_congr rfl
  intro B hb
  change total A.profit q (look R (number R (pick B))).labels = _
  rw [look_number (v.live _ hb)]

theorem offer_good (a : A.OK) (sol : A.Solves θ f) (hx : A.admissible s X)
    (hy : Y ∈ A.offer f prev s X) : A.admissible s Y := by
  rw [offer_eq a] at hy
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
  have inc := short_sub a prev s X
  obtain ⟨z,p⟩ := sol.legal _ (inc.trans (available_sub ..)) _ hz
  exact drop_join hx (z.trans inc) p

theorem update_good (a : A.OK) (sol : A.Solves θ f) (hy : Y ∈ A.update f prev s) :
    A.admissible s Y := by
  rcases mem_insert.mp (retain_subset _ _ hy) with rfl|m
  · exact empty_legal _ _
  obtain ⟨X,hx,hh⟩ := mem_biUnion.mp m
  exact offer_good a sol (mem_filter.mp hx).2 hh

theorem update_card (a : A.OK) (sol : A.Solves θ f) (prev : Cache) (s : State) :
    (A.update f prev s).card ≤ (capacity A.g * A.J + 1)^2 := by
  apply retain_card
  intro Y hy q
  rcases mem_insert.mp hy with rfl|m
  · simp
  obtain ⟨X,hx,hh⟩ := mem_biUnion.mp m
  have z := offer_good a sol (mem_filter.mp hx).2 hh
  exact total_bound a (z.1.trans (allowed_sub ..)) z.2 q

theorem list_offer (a : A.OK) (sol : A.Solves θ f)
    (el : ∀ i ∈ I, Eligible A.plane i) (hp : Packed A.plane I)
    (vf : Faces.Valid A.plane I A.t F)
    {pick : Bag → Record A.width} (v : Assigned (A.records prev s X) F pick)
    (hx : X ∈ A.designations prev s) :
    ∃ Z ∈ A.update f prev s,
      (total A.profit false X : ℝ) +
        (1-θ) * (↑(∑ B ∈ F, total A.profit false (pick B).labels) : ℝ)
          ≤ total A.profit false Z ∧
      total A.profit true X + (∑ B ∈ F, total A.profit true (pick B).labels)
          ≤ total A.profit true Z := by
  obtain ⟨Y,hy,py,eq⟩ := short_witness a el hp vf v
  have sub := short_sub a prev s X
  have legal := sub.trans (available_sub ..)
  obtain ⟨W,hw,k,p⟩ := sol.works _ legal _ hy py
  have dis : Disjoint X W :=
    apart_of_clear fun i hi j hj e => (mem_filter.mp (sub ((sol.legal _ legal _ hw).1 hj))).2
      _ hi (meets_symm e)
  have offer : X ∪ W ∈ A.offer f prev s X := by
    rw [offer_eq a]
    exact mem_image_of_mem _ hw
  have m : X ∪ W ∈ insert (∅ : IDs) ((A.designations prev s).biUnion (A.offer f prev s)) :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨X,hx,offer⟩)
  obtain ⟨Z,hz,tz⟩ := retain_total A.profit m
  refine ⟨Z,hz,?_⟩
  rw [tz false,tz true,total_union _ _ dis,total_union _ _ dis,← eq false,← eq true,
    Nat.cast_add]
  exact ⟨add_le_add_right k _,Nat.add_le_add_left p _⟩

end Layer
