module

public import LibraryChallenge
public import Library.Grid
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section


open Classical Finset
noncomputable section
namespace PackingGrid

namespace Table
variable {b g h : ℕ} {A : Table b} {r u x : ℕ} {S : IDs}

lemma same_filter {f : ℕ → ℝ} {a c : ℝ}
    (eq : (S.filter (fun i => f i < a)).card = (S.filter (fun i => f i < c)).card) :
    S.filter (fun i => f i < a) = S.filter (fun i => f i < c) := by
  rcases le_total a c with e | e
  · exact eq_of_subset_of_card_le (fun _ m => mem_filter.mpr
      ⟨(mem_filter.mp m).1, lt_of_lt_of_le (mem_filter.mp m).2 e⟩) eq.ge
  · exact (eq_of_subset_of_card_le (fun _ m => mem_filter.mpr
      ⟨(mem_filter.mp m).1, lt_of_lt_of_le (mem_filter.mp m).2 e⟩) eq.le).symm

lemma rank_test (hx : x ∈ S) (rep : A.Represents S r u) (k : Fin b) (d : Direction) :
    lastEnd A.plane (A.slot r k) d ≤ firstEnd A.plane x d ↔
    lastEnd A.plane (A.slot u k) d ≤ firstEnd A.plane x d := by
  have e := same_filter (S := S) (f := fun i => firstEnd A.plane i d)
    (a := lastEnd A.plane (A.slot r k) d) (c := lastEnd A.plane (A.slot u k) d) (rep.2.2 k d)
  have mx := congrArg (fun W : IDs => x ∈ W) e
  simpa only [← not_lt, mem_filter, hx, true_and] using not_congr (Iff.of_eq mx)

abbrev Codes (b s : ℕ) := ℕ × (Fin b → Direction → Fin (s+1))

def code (A : Table b) (S : IDs) (r : ℕ) : Codes b S.card :=
  (A.key r, fun k d => ⟨A.rank S r k d, Nat.lt_succ_of_le
    (card_le_card (filter_subset _ _))⟩)

lemma count_codes (A : Table b) (S : IDs) :
    (A.pool.image (A.code S)).card ≤ (A.pool.image A.key).card * (S.card+1)^(4*b) := by
  have sub : A.pool.image (A.code S) ⊆
      A.pool.image A.key ×ˢ (univ : Finset (Fin b → Direction → Fin (S.card+1))) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_image.mpr ⟨r,hr,rfl⟩,mem_univ _⟩
  have hsub := card_le_card sub
  simpa [card_product, Fintype.card_fun, Direction, pow_mul] using hsub

lemma select (A : Table b) (S : IDs) :
    ∃ U ⊆ A.pool, U.card ≤ (A.pool.image A.key).card * (S.card+1)^(4*b) ∧
      ∀ r ∈ A.pool, ∃ u ∈ U, A.Represents S r u := by
  let C := A.pool.image (A.code S)
  let fiber := fun v => A.pool.filter fun r => A.code S r = v
  have ex (v : Codes b S.card) :
      ∃ u, v ∈ C → u ∈ fiber v ∧ ∀ r ∈ fiber v, A.limit r ≤ A.limit u := by
    by_cases hv : v ∈ C
    · obtain ⟨r,hr,e⟩ := mem_image.mp hv
      obtain ⟨u,hu,m⟩ := exists_max_image (fiber v) A.limit ⟨r,mem_filter.mpr ⟨hr,e⟩⟩
      exact ⟨u,fun _ => ⟨hu,m⟩⟩
    · exact ⟨0,fun h' => (hv h').elim⟩
  let pick := fun v => (ex v).choose
  have spec (v) (hv : v ∈ C) : pick v ∈ fiber v ∧
      ∀ r ∈ fiber v, A.limit r ≤ A.limit (pick v) := (ex v).choose_spec hv
  refine ⟨C.image pick, ?_, card_image_le.trans (count_codes A S), ?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (spec v hv).1).1
  intro r hr
  have mr : A.code S r ∈ C := mem_image.mpr ⟨r,hr,rfl⟩
  obtain ⟨hu,hm⟩ := spec _ mr
  obtain ⟨pu,eu⟩ := mem_filter.mp hu
  refine ⟨_,mem_image.mpr ⟨_,mr,rfl⟩, ⟨pu,congrArg Prod.fst eu⟩,
    hm _ (mem_filter.mpr ⟨hr,rfl⟩), ?_⟩
  intro k d
  exact (congrArg (fun c => (c.2 k d).val) eu).symm

lemma step_exists (ok : A.Valid g) (hs : S ⊆ A.allowed) :
    ∃ S', A.Step g S S' := by
  obtain ⟨U, sub, bd, cov⟩ := select A S
  refine ⟨S ∪ U.biUnion A.labels, subset_union_left, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with m|m
    · exact hs m
    obtain ⟨u,hu,xu⟩ := mem_biUnion.mp m
    exact ok.allowedLabel _ (sub hu) xu
  · have c := card_biUnion_le_card_mul U A.labels ((2*(g+1))^2)
      (fun u hu => packing_size _ _ ok.grid (ok.eligible u (sub hu)) (ok.packing u (sub hu)))
    exact (card_union_le _ _).trans (Nat.add_le_add_left (c.trans (Nat.mul_le_mul_right _ bd)) _)
  · intro r hr
    obtain ⟨u,hu,rep⟩ := cov r hr
    exact ⟨u,rep,fun _ m => mem_union.mpr (.inr (mem_biUnion.mpr ⟨u,hu,m⟩))⟩

lemma build (ok : A.Valid g) (h : ℕ) : ∃ S, A.Run g h S := by
  let F := {s : IDs // s ⊆ A.allowed}
  let start : F := ⟨∅,empty_subset _⟩
  let next : F → F := fun s => ⟨(step_exists ok s.property).choose,
    (step_exists ok s.property).choose_spec.legal⟩
  let R := Nat.rec (motive := fun _ => F) start (fun _ q => next q)
  exact ⟨fun n => (R n).val, rfl, fun t _ => (step_exists ok (R t).property).choose_spec⟩

lemma mono_size {s t : ℕ} (le : s ≤ t) : A.nextSize g s ≤ A.nextSize g t := by
  exact Nat.add_le_add le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _)))

lemma run_bound {R : ℕ → IDs} (run : A.Run g h R) (t : ℕ) (ht : t ≤ h) :
    (R t).card ≤ A.sizeBound g t ∧ R t ⊆ A.allowed := by
  induction t with
  | zero =>
    rw [run.1]
    exact ⟨Nat.zero_le _,empty_subset _⟩
  | succ t ih =>
    have step := run.2 t ht
    exact ⟨step.small.trans (mono_size (ih (Nat.le_of_succ_le ht)).1),step.legal⟩

lemma run_mono {R : ℕ → IDs} (run : A.Run g h R) {s t : ℕ} (st : s ≤ t) (ht : t ≤ h) :
    R s ⊆ R t := by
  induction st with
  | refl => exact Subset.refl _
  | @step t _ ih =>
    exact (ih (Nat.le_of_succ_le ht)).trans (run.2 t ht).grows

end Table
end PackingGrid
