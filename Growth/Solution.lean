module

public import Growth.Global
public import Upper.Solution

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

open GridMW

/-- The enumeration count adds up the LP rows, one charge per global
table update and split option, coarse-grid tests, layer states,
designations, records, short lists, and separator choices at each
recursive call. It counts repeated invocations separately. -/
def enumerated (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :=
  let t := positive s w
  if t.Nonempty then
    let A := build t R w (dualPrices t R w) (parameters (tolerance ε) t.card)
    A.cloud.atoms.card + both A
  else 0

/-- A size bound for every fixed positive accuracy, uniform over the
real input data. This counts enumerated objects, not machine steps. -/
theorem polynomial (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values),
      enumerated ε s R w ≤ (s.card + 2)^k := by
  obtain ⟨k,hk⟩ := ((refl (fun n : ℕ => n)).pow 2).add
    (full_poly (fun n : ℕ => n) (tolerance ε))
  refine ⟨k,?_⟩
  intro s R w
  unfold enumerated
  dsimp only
  split
  next ne =>
    let t := positive s w
    let a := parameters (tolerance ε) t.card
    let π := dualPrices t R w
    let A := build t R w π a
    obtain ⟨hp,hq,_⟩ := choose_tolerance he
    have hw : ∀ i ∈ t, 0 < w i := fun _ m => (mem_filter.mp m).2
    have v : A.Valid := build_valid (scale_valid _ hp hq.le) hw
      (dualPrices_ok ne (fun i m => (hw i m).le))
    obtain ⟨l,r⟩ := limited t R w π a
    have size : t.card ≤ s.card := card_filter_le _ _
    exact (Nat.add_le_add l.atoms (both_cap v l r)).trans ((hk t.card).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) k))
  next => exact Nat.zero_le _

theorem cached_correctness :
    MWISR.Approximation (cachedAlgorithm MWISR.method) :=
  cached_guarantee MWISR.method MWISR.method_correct

theorem same_program : cachedAlgorithm MWISR.method = MWISR.algorithm :=
  cached_eq MWISR.method

/-- The global recurrence can be evaluated once per table entry. -/
theorem updates (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :
    (cachedRun MWISR.method ε s R w).2 ≤ totalUpdateLimit (tolerance ε) s.card :=
  cached_run_updates _ _ _ _ _

end Growth
