module

public import Layer.Assign

@[expose] public section

/-! The cardinality budget is an analysis parameter only. A child
containing more than half the budget is unique and its answer is not
subjected to the short-list loss a second time. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

variable {z : Hole} {rank : ℕ → ℕ}

structure Row (A : Instance) (θ : ℝ) (s : State) (L : Finset IDs) : Prop where
  legal : ∀ Y ∈ L, A.admissible s Y
  works : ∀ (I : IDs), A.admissible s I → ∀ i : ℕ, I.card ≤ 2^i →
    ∀ rank, Net.Ranking (Contact A.plane) I rank A.t →
    ∃ Y ∈ L, preserves A.profit ((1-θ)^(i+1)) I Y

namespace Plan
variable (P : Plan A s I)

def large (i : ℕ) (z : Hole) : Prop := 2^(i-1) < (P.residents z).card

def budget (i : ℕ) (z : Hole) := if P.large i z then i else i-1

theorem size (cap : I.card ≤ 2^i) (z : Hole) :
    (P.residents z).card ≤ 2^(P.budget i z) := by
  unfold budget
  split_ifs with h
  · exact (card_le_card (P.residents_sub z)).trans cap
  · exact not_lt.mp h

theorem one (cap : I.card ≤ 2^i) : (P.slots.filter (P.large i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz k hk
  by_contra ne
  obtain ⟨a,m⟩ := mem_filter.mp hz
  obtain ⟨b,n⟩ := mem_filter.mp hk
  unfold large at m n
  have sum := card_le_card (union_subset (P.residents_sub z) (P.residents_sub k))
  rw [card_union_of_disjoint (P.disjoint_residents a b ne)] at sum
  have h : (2:ℕ)^i ≤ 2^(i-1) + 2^(i-1) := by
    cases i with
    | zero => simp
    | succ i => simp only [Nat.add_sub_cancel,pow_succ]; omega
  omega

theorem tiny (cap : I.card ≤ 2^0) (hz : z ∈ P.slots) : P.residents z = ∅ := by
  by_contra no
  have n := nonempty_iff_ne_empty.mpr no
  have ne := P.rule.nonempty (n.mono (P.residents_sub z))
  have sum := card_le_card (union_subset (layer_subset A.plane I) (P.residents_sub z))
  rw [card_union_of_disjoint (P.disjoint_layer hz)] at sum
  have a := card_pos.mpr n
  have b := card_pos.mpr ne
  simp only [pow_zero] at cap
  omega

end Plan

variable {P : Plan A s I}

def Accurate (W : Fill P prev) (θ : ℝ) (i : ℕ) :=
  ∀ z ∈ P.slots,
    preserves A.profit ((1-θ)^(P.budget i z+1)) (P.residents z) (W.chosen z)

theorem Plan.answers (P : Plan A s I) (cap : I.card ≤ 2^i)
    (hr : Net.Ranking (Contact A.plane) I rank A.t)
    (before : ∀ c ∈ A.states, A.level c < A.level s → Row A θ c (prev c)) :
    ∃ W : Fill P prev, Accurate W θ i := by
  have step (z) (hz : z ∈ P.slots) :=
    before _ (P.info hz).1 (P.earlier hz)
  have result (z) (hz : z ∈ P.slots) :=
    (step _ hz).works _ (P.original hz) (P.budget i z) (P.size cap z) _
      (rank_restrict hr (P.residents_sub z))
  let pick (z) := if h : z ∈ P.slots then (result _ h).choose else ∅
  have ok (z) (hz : z ∈ P.slots) : pick z ∈ prev (P.state z) ∧
      preserves A.profit ((1-θ)^(P.budget i z+1)) (P.residents z) (pick z) := by
    simp only [pick,dite_eq_left hz]
    exact (result _ hz).choose_spec
  exact ⟨⟨pick,fun z h => (step _ h).legal _ (ok _ h).1,fun z h => (ok _ h).1⟩,
    fun z h => (ok _ h).2⟩

namespace Accurate
variable {W : Fill P prev}

theorem child (h : Accurate W θ i) (lo : 0 ≤ 1-θ)
    (cap : I.card ≤ 2^i) (hz : z ∈ P.slots) :
    (1-θ)^(i+1) * (total A.profit false (P.residents z) : ℝ) ≤
      (↑(if P.large i z then total A.profit false (W.chosen z) else 0) : ℝ) +
        (1-θ) * (total A.profit false (W.rest (P.large i) z) : ℝ) := by
  have k := (h z hz).1
  by_cases b : P.large i z
  · simpa [Plan.budget,b,Fill.rest] using k
  · simp only [Plan.budget,ite_eq_right b] at k
    simp only [Fill.rest,ite_eq_right b,Nat.cast_zero,zero_add]
    cases i with
    | zero =>
      rw [P.tiny cap hz,total_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg lo (Nat.cast_nonneg _)
    | succ i =>
      simp only [Nat.add_sub_cancel] at k
      rw [pow_succ' _ (i+1),mul_assoc]
      exact mul_le_mul_of_nonneg_left k lo

theorem price (h : Accurate W θ i) (hz : z ∈ P.slots) :
    total A.profit true (P.residents z) ≤
      (if P.large i z then total A.profit true (W.chosen z) else 0) +
        total A.profit true (W.rest (P.large i) z) := by
  by_cases b : P.large i z <;> simpa [Fill.rest,b] using (h z hz).2

theorem advance (h : Accurate W θ i) (a : A.OK) (sol : A.Solves θ f)
    (lo : 0 ≤ 1-θ) (hi : 1-θ ≤ 1) (cap : I.card ≤ 2^i) :
    ∃ Z ∈ A.update f prev s, preserves A.profit ((1-θ)^(i+1)) I Z := by
  obtain ⟨Z,hz,k,v⟩ := W.offer (P.large i) a sol (P.one cap)
  refine ⟨Z,hz,?_,?_⟩
  · apply le_trans _ k
    have sum := sum_le_sum fun z (m : z ∈ P.slots) => h.child lo cap m
    have edge : (1-θ)^(i+1) ≤ 1-θ := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one lo hi (show 1 ≤ i+1 by omega))
    have layerPart := mul_le_mul_of_nonneg_right edge
      (Nat.cast_nonneg (α := ℝ) (total A.profit false (layer A.plane I)))
    rw [P.total_partition,W.extra_sum]
    simp only [Nat.cast_add,Nat.cast_sum]
    rw [sum_add_distrib,←mul_sum,←mul_sum] at sum
    linarith only [sum,layerPart]
  · apply le_trans _ v
    have sum := sum_le_sum fun z (m : z ∈ P.slots) => h.price m
    rw [P.total_partition,W.extra_sum]
    rw [sum_add_distrib] at sum
    omega

end Accurate

theorem row_step (a : A.OK) (sol : A.Solves θ f) (lo : 0 ≤ 1-θ) (hi : 1-θ ≤ 1)
    (hs : s ∈ A.states) (before : ∀ c ∈ A.states, A.level c < A.level s → Row A θ c (prev c)) :
    Row A θ s (A.update f prev s) := by
  refine ⟨fun _ hy => update_good a sol hy,?_⟩
  intro I legal i cap rank hr
  obtain ⟨P⟩ := plan_exists hs legal hr
  obtain ⟨W,w⟩ := P.answers cap hr before
  exact w.advance a sol lo hi cap

end Layer
