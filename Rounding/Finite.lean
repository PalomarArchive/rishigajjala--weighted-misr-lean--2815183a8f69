module

public import MWISR.Algorithm
public import MWISR.Sampling
public import RectangleModel
public import LPShare.Solution

@[expose] public section

open Classical Finset
noncomputable section
namespace MWISR

namespace PackingLP

/-- The finite label and removal computation used by this part of the proof. -/
abbrev LabelProcedure :=
  ∀ (u : Family) (R : Rectangles) (m : Mass) (L : ℕ),
    (∀ i ∈ u, 0 < m i) → DepthAtMost u R m (4^L) → GeoCert u R m L

def passes (s : Family) := Nat.clog 4 (2*s.card)
def copies (s : Family) := 4^passes s

/-- Every input LP optimum determines the discrete instance. -/
def tables (f : LabelProcedure) {s : Family} {R : Rectangles} {x : Values}
    (hx : Feas s R x) :
    GeoCert (active s (copies s) x) R (masses (copies s) x) (passes s) :=
  f _ _ _ _ (fun _ h => (mem_filter.mp h).2) (floor_depth hx _)

def integral {u : Family} {R : Rectangles} {m : Mass} {L : ℕ}
    (G : GeoCert u R m L) (w : Values) :=
  let a := LPShare.allocate G
  let z := selectedVector u R w (ticks L) (G.z a)
  Extraction.produce u R w z

def takeOptimum (f : LabelProcedure) {s : Family} {R : Rectangles} {w x : Values}
    (h : Optimal s R w x) := integral (tables f h.1) w

def solve (f : LabelProcedure) : LPAlgorithm :=
  fun s R w => takeOptimum f (exists_optimal s R w).choose_spec

variable {s : Family} {R : Rectangles} {w x : Values}

lemma copies_lower (s : Family) : 2*s.card ≤ copies s :=
  Nat.le_pow_clog (by decide) _

lemma copies_upper (s : Family) : copies s ≤ 8*s.card+1 := by
  by_cases h : s.card = 0
  · simp [copies,passes,h]
  have q : 1 < 2*s.card := by omega
  have t : 0 < passes s := Nat.clog_pos (by decide) q
  have k : 4^(passes s).pred < 2*s.card := Nat.pow_pred_clog_lt_self 4 q
  unfold copies
  have p : 4^passes s = 4^(passes s).pred*4 := by
    rw [← pow_succ,← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos t]
  omega

theorem optimal_result (f : LabelProcedure) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : Optimal s R w x) :
    takeOptimum f hx ∈ packings s R ∧
    gain s w x ≤ 262144 * ∑ i ∈ takeOptimum f hx, w i := by
  let L := passes s
  let N := copies s
  let t := active s N x
  let m := masses N x
  let G := tables f hx.1
  let a := LPShare.allocate G
  let z := selectedVector t R w (ticks L) (G.z a)
  have hnr : (N : ℝ) = (4 : ℝ)^L := by simp [N,copies,L]
  have hpos : 0 < (N : ℝ) := by rw [hnr]; positivity
  have ht : t ⊆ s := filter_subset _ _
  have hct : ∀ i ∈ t, 0 ≤ w i := fun i hi => hw i (ht hi)
  have hxt : ∀ i ∈ t, 0 < x i := by
    intro i hi
    have hmi : 0 < m i := (mem_filter.mp hi).2
    have hi' : 1 ≤ (N : ℝ) * x i := Nat.floor_pos.mp hmi
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hi') hpos.le
  have hn : Nested t R m w := nested_of_optimal hx ht hxt
  obtain ⟨hz,hb⟩ := selected_bound G a (LPShare.allocate_ok G) hct hn
  obtain ⟨hu,hdis,hg⟩ := Extraction.produce_ok t R w z hct hz
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (hu.trans ht),hdis⟩,?_⟩
  change gain s w x ≤ 262144 * ∑ i ∈ Extraction.produce t R w z, w i
  have b : (∑ i ∈ t, (m i : ℝ)*w i) ≤ 131072*(4 : ℝ)^L*(gain t w z-loss t R w z) := hb
  rw [← hnr] at b
  have he := b.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hf : (N : ℝ) * gain s w x ≤ 2 * (∑ i ∈ t, (m i : ℝ) * w i) :=
    floor_gain hw hx (copies_lower s)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he,hf]

theorem solve_ok (f : LabelProcedure) : LPApproximation (solve f) := by
  intro s R w hw
  have hx := (exists_optimal s R w).choose_spec
  obtain ⟨m,k⟩ := optimal_result f hw hx
  exact ⟨m,fun _ hu => (hx.2 _ hu).trans k⟩

end PackingLP

end MWISR
