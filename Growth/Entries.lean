module

public import Growth.Search
public import Glue.EndToEnd
public import Upper.Build

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

open GridMW

/-! Count the actual calls, with multiplicities, including all candidate
designations and all recursive trials. A leaf may skip the trials, so
the charge for that leaf is an upper bound. -/

lemma count {X : Type*} {S : Finset X} {f : X → ℕ} {k m : ℕ}
    (s : S.card ≤ k) (h : ∀ i ∈ S, f i ≤ m) : (∑ i ∈ S, f i) ≤ k*m := by
  rw [← smul_eq_mul]
  exact (sum_le_card_nsmul _ _ _ h).trans (Nat.mul_le_mul_right _ s)

abbrev Job := Inner.Task

def stage (t : Job) : Layer.Instance :=
  ⟨t.plane,t.all,t.profit,t.A.scale.g,t.J,rankHeight t.A.scale.α⟩

def acc (a : Scale) := discount a.α a.g
def solveShort (t : Job) := Short.compute t.problem (acc t.A.scale)

def trialCharge (Z : Short.Problem) (θ : ℝ) (V : Short.Ids) :=
  let p := Short.plan Z (Short.live Z V) θ
  1 + V.card + p.budget + Short.callCount Z θ V * (1+p.menu.card)

def innerCharge (t : Job) (s : Faces.State) (X : IDSet) :=
  let A := stage t
  let p := A.entries (solveShort t) (A.level s)
  (A.records p s X).card + trialCharge t.problem (acc t.A.scale) (A.short p s X)

def stateCharge (t : Job) (s : Faces.State) :=
  let A := stage t
  let p := A.entries (solveShort t) (A.level s)
  1 + ∑ X ∈ A.designations p s, innerCharge t s X

def localCharge (t : Job) := ∑ s ∈ (stage t).states, stateCharge t s

def trialBound (a : Scale) :=
  1 + listSize a + searchBound a + searchBound a * (1+searchBound a)

def tableBound (a : Scale) (N : ℕ) :=
  (N + a.g + maxProfit a + 2) ^ Layer.tableExponent (rankHeight a.α)

def localBound (a : Scale) (N : ℕ) :=
  let b := tableBound a N
  b * (1 + b * (b + trialBound a))

variable {t : Job} {N : ℕ} {V : IDSet} {Z : Short.Problem} {a : Scale}

lemma trial_cost (e : Z.d = a.k) (s : V.card ≤ listSize a) :
    trialCharge Z (acc a) V ≤ trialBound a := by
  have u := (card_le_card (Short.live_sub Z V)).trans s
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left s _) (budget_cap e u))
    (Nat.mul_le_mul (calls_cap e s) (Nat.add_le_add_left (menu_cap e u) _))

lemma base_bound (u : t.all.card ≤ N) :
    (t.all.card + t.A.scale.g + t.J + 2) ^ Layer.tableExponent (rankHeight t.A.scale.α)
      ≤ tableBound t.A.scale N := by
  unfold tableBound
  rw [maxProfit_eq]
  exact Nat.pow_le_pow_left (by omega) _

lemma stage_ok (v : t.Valid) : (stage t).OK := v.layer

lemma stage_solves (v : t.Valid) : (stage t).Solves (acc t.A.scale) (solveShort t) :=
  Short.run_pos v.short (discount_bound v.h.scales.pos v.h.scales.small _).1

lemma inner_bound (u : t.all.card ≤ N) (v : t.Valid) (s : Faces.State) (X : IDSet) :
    innerCharge t s X ≤ tableBound t.A.scale N + trialBound t.A.scale := by
  unfold innerCharge
  dsimp only
  refine Nat.add_le_add ?_ (trial_cost rfl (Layer.short_size (stage_ok v) _ _ _))
  exact (Layer.records_card (stage_ok v) (stage_solves v) _ _ _).trans
    ((Layer.record_power _ _ _ _).trans (base_bound u))

theorem local_bound (u : t.all.card ≤ N) (v : t.Valid) :
    localCharge t ≤ localBound t.A.scale N := by
  unfold localCharge localBound
  dsimp only
  refine count ((Layer.states_card _).trans ((Layer.state_power _ _ _ _).trans
    (base_bound u))) ?_
  intro s _
  unfold stateCharge
  dsimp only
  apply Nat.add_le_add_left
  exact count ((Layer.designations_card (stage_ok v) (stage_solves v) _ _).trans
    ((Layer.menu_power _ _ _ _).trans (base_bound u))) (fun _ _ => inner_bound u v s _)

variable {ι : Type*} {b f g h : ι → ℕ}

lemma trial_poly (b : ι → ℕ) (α : ℝ) :
    Poly b (fun i => trialBound (parameters α (b i))) := by
  have x := search_poly b α
  have y := (len_poly b).comp (list_poly b α)
  exact (((const _ 1).add y).add x).add (x.mul ((const _ 1).add x))

lemma table_poly (n : Poly b f) (α : ℝ) :
    Poly b (fun i => tableBound (parameters α (b i)) (f i)) := by
  have x := (len_poly b).comp (anchors b α)
  have y := (len_poly b).comp (profits b α)
  exact (((n.add x).add y).add (const _ 2)).pow (Layer.tableExponent (rankHeight α))

lemma local_poly (n : Poly b f) (α : ℝ) :
    Poly b (fun i => localBound (parameters α (b i)) (f i)) := by
  have x := table_poly n α
  exact x.mul ((const _ 1).add (x.mul (x.add (trial_poly b α))))

end Growth
