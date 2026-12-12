module

public import Layer.Fill
public import Layer.List

@[expose] public section

/-! Every bag with its selected cavity fillings is an enumerated record.
The library compares to the sum of these records, excluding the one
large child. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

namespace Fill
variable {P : Plan A s I} (W : Fill P prev) (H : Hole → Prop)

theorem placed (hb : B ∈ P.forest) (hi : i ∈ W.labels H B) :
    i ∈ B.core ∨ ∃ E, Cavity A.plane B.tuple E ∧ Inside A.plane i E := by
  rcases mem_union.mp hi with v|v
  · exact Or.inl v
  obtain ⟨E,e,_,x⟩ := W.contents_mem H hb v
  exact Or.inr ⟨E,(P.hole_info e).2,W.cell e x⟩

theorem incoming_test (hb : B ∈ P.forest) {a : ℕ} {d : Direction}
    (e : B.incoming = some (a,d)) : Eligible A.plane a ∧
    ∀ i ∈ W.labels H B, ¬Meets A.plane a i ∧ (Contact A.plane a i → SideToward A.plane a i d) := by
  have al := P.tuple_sub hb (mem_union_right _ (port_mem.mpr ⟨d,e⟩))
  have safe := (P.valid.body _ hb).2.2.2.2
  refine ⟨P.eligible al,?_⟩
  intro i hi
  have no : a ∉ W.labels H B := by
    intro m
    rcases mem_union.mp m with x|x
    · exact (safe _ _ e).1 x
    · exact disjoint_left.mp (W.contents_dis H hb) al x
  have m := W.labels_sub H hb hi
  have ne : a ≠ i := fun eq => no (eq.symm ▸ hi)
  have miss := W.admissible.2 _ (mem_union_left _ al) _ m ne
  exact ⟨miss,incomingTheorem _ B _ _ _ (P.eligible al) (allows_of_sub W.admissible.1 _ m).1
    miss safe e (W.placed H hb hi)⟩

theorem record (hb : B ∈ P.forest) :
    ∃ r ∈ A.records prev s (W.extra H), core r.slot = B.core ∧
      r.incoming = B.incoming ∧ r.labels = W.labels H B := by
  have sub := (P.exposed_allowed).trans (allowed_sub A s)
  obtain ⟨n,b,_⟩ := P.valid.body _ hb
  obtain ⟨v,hv,k⟩ := pad (b := A.width) ((P.core_sub hb).trans sub) n b
  let r : Record A.width := ⟨v,B.incoming,W.labels H B⟩
  have valid : r.valid A.plane (A.available s (W.extra H)) := by
    refine ⟨W.labels_available H hb,packed_mono W.admissible.2 (W.labels_sub H hb),?_,
      fun _ _ eq => W.incoming_test H hb eq,?_⟩
    · change core v ⊆ W.labels H B
      rw [k]
      exact subset_union_left
    · intro i hi
      simp only [r,Record.tuple,k]
      exact W.placed H hb hi
  have port_ok : B.incoming ∈ options (A.input ×ˢ (univ : Finset Direction)) := by
    cases e : B.incoming with
    | none => exact none_mem _
    | some u =>
      have ui : u.1 ∈ port B.incoming := port_mem.mpr ⟨u.2,e⟩
      exact some_mem (mem_product.mpr
        ⟨sub (P.tuple_sub hb (mem_union_right _ ui)),mem_univ _⟩)
  refine ⟨r,mem_filter.mpr ⟨?_,valid⟩,k,rfl,rfl⟩
  refine mem_biUnion.mpr ⟨(v,B.incoming),mem_product.mpr ⟨hv,port_ok⟩,?_⟩
  dsimp only
  rw [k]
  refine mem_image.mpr ⟨W.contents H B,?_,rfl⟩
  exact combination (fun _ he => W.menu H hb he)

theorem assign :
    ∃ pick, Assigned (A.records prev s (W.extra H)) P.forest pick ∧
      ∀ B ∈ P.forest, (pick B).labels = W.labels H B := by
  let pick (B : Bag) := if hb : B ∈ P.forest then (W.record H hb).choose else default
  have spec (B) (hb : B ∈ P.forest) :
      pick B ∈ A.records prev s (W.extra H) ∧ core (pick B).slot = B.core ∧
      (pick B).incoming = B.incoming ∧ (pick B).labels = W.labels H B := by
    simp only [pick,dite_eq_left hb]
    exact (W.record H hb).choose_spec
  exact ⟨pick,⟨fun B h => (spec B h).1,fun B h => (spec B h).2.1,
    fun B h => (spec B h).2.2.1⟩,fun B h => (spec B h).2.2.2⟩

theorem contents_total (hb : B ∈ P.forest) (q : Bool) :
    total A.profit q (W.labels H B) = total A.profit q B.core +
      ∑ E ∈ chambers A.plane B.tuple, total A.profit q (W.rest H (B,E)) := by
  have sep := Disjoint.mono_left (P.core_sub hb) (W.contents_dis H hb)
  rw [labels,total_union _ _ sep]
  apply congrArg (total A.profit q B.core + ·)
  apply total_biUnion
  intro E he G hg ne
  have z : (B,E) ∈ P.slots := mem_holes.mpr ⟨hb,mem_chambers.mp he⟩
  have k : (B,G) ∈ P.slots := mem_holes.mpr ⟨hb,mem_chambers.mp hg⟩
  exact disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (W.separated z k (fun eq => ne (Prod.mk.inj eq).2))
      (W.rest_mem H hx).2 (W.rest_mem H hy).2

theorem record_sum (q : Bool) :
    (∑ B ∈ P.forest, total A.profit q (W.labels H B)) =
      total A.profit q (layer A.plane I) +
      ∑ z ∈ P.slots, total A.profit q (W.rest H z) := by
  rw [P.exposed_sum,Plan.slots,hole_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ hb => W.contents_total H hb q

theorem extra_sum (q : Bool) :
    total A.profit q (W.extra H) =
      ∑ z ∈ P.slots, if H z then total A.profit q (W.chosen z) else 0 := by
  have dis : (↑(P.slots.filter H) : Set Hole).PairwiseDisjoint W.chosen :=
    fun _ v _ k => W.separated (mem_filter.mp v).1 (mem_filter.mp k).1
  rw [extra,total_biUnion _ _ dis,sum_filter]

theorem offer (a : A.OK) (sol : A.Solves θ f) (one : (P.slots.filter H).card ≤ 1) :
    ∃ Z ∈ A.update f prev s,
      (total A.profit false (W.extra H) : ℝ) +
        (1-θ) * (↑(total A.profit false (layer A.plane I) +
          ∑ z ∈ P.slots, total A.profit false (W.rest H z)) : ℝ) ≤ total A.profit false Z ∧
      total A.profit true (W.extra H) + (total A.profit true (layer A.plane I) +
          ∑ z ∈ P.slots, total A.profit true (W.rest H z)) ≤ total A.profit true Z := by
  obtain ⟨pick,v,eq⟩ := W.assign H
  have ans := list_offer a sol (fun _ hi => P.eligible hi) P.exposed_pack P.valid v
    (W.designation H one)
  have rewrite (q) : (∑ B ∈ P.forest, total A.profit q (pick B).labels) =
      (total A.profit q (layer A.plane I) +
          ∑ z ∈ P.slots, total A.profit q (W.rest H z)) :=
    (sum_congr rfl fun B hb => congrArg _ (eq B hb)).trans (W.record_sum H q)
  rw [rewrite false,rewrite true] at ans
  exact ans

end Fill
end Layer
