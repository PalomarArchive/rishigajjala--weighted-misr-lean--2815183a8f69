module

public import MWISR.GeoPairs
public import MWISR.ShareLoad
public import MWISR.Ticks

@[expose] public section

/-!
An ordered charge for one pair of portions. We write the two charges paid
at the source as one quantity 'outer'. The other two charges, paid at
the target, involve its equal-scale load and its smaller-scale bill.
-/
noncomputable section
open Classical Finset
namespace MWISR.Charge
open ShareProof

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable (G : GeoCert s R m L) (a : Shares) (c : Values)

/-- A corner or one of the two marks of the first box is in the second. -/
def boundary (i j : ℕ) : Prop :=
  (R i).corner (R j) ∨ (R i).markIn (R j) (G.mark i)

def outer (W i j : ℕ) : ℝ :=
  (if Window G W i j ∧ boundary G i j then c i else 0) +
  (if Window G W i j ∧ (R j).Inside (R i) then c j else 0)

def same (W i j : ℕ) (e : Bool) : ℝ :=
  if G.wide W e i j e then a W i e else 0

def small (W i j : ℕ) (e : Bool) : ℝ :=
  ∑ d : Bool, if G.narrow W d i j e then a W i e else 0

def per (W w i j : ℕ) (e : Bool) : ℝ :=
  a W i e / W * (outer G c W i j * a w j e) +
  (if w = W then c j * a W j e / W * same G a W i j e else 0) +
  (if w < W then c j * a w j e / W * small G a W i j e else 0)

/-- After summing out the second scale. -/
def cap (W i j : ℕ) (e : Bool) : ℝ :=
  a W i e / W * (outer G c W i j * m j) +
  c j * a W j e / W * same G a W i j e +
  c j * below L a W j / W * small G a W i j e

def total (i j : ℕ) : ℝ := ∑ W ∈ scales L, ∑ e : Bool, cap G a c W i j e

variable {G a c} {W w i j : ℕ} {e : Bool}
variable (ha : SharesOK G a) (hc : ∀ i ∈ s, 0 ≤ c i)
include hc in
lemma outer_nn (hi : i ∈ s) (hj : j ∈ s) : 0 ≤ outer G c W i j := by
  have ci := hc i hi
  have cj := hc j hj
  unfold outer
  split <;> split <;> positivity

include ha in
lemma same_nn (hW : W ∈ scales L) (hi : i ∈ s) : 0 ≤ same G a W i j e := by
  have hi' := ha.nonneg W hW i hi e
  unfold same
  split <;> positivity

include ha in
lemma small_nn (hW : W ∈ scales L) (hi : i ∈ s) : 0 ≤ small G a W i j e := by
  have hi' := ha.nonneg W hW i hi e
  apply sum_nonneg
  intro d _
  split <;> positivity

include ha hc in
lemma per_parts (hW : W ∈ scales L) (hw : w ∈ scales L) (hi : i ∈ s) (hj : j ∈ s) :
    0 ≤ a W i e / W * (outer G c W i j * a w j e) ∧
    0 ≤ (if w = W then c j * a W j e / W * same G a W i j e else 0) ∧
    0 ≤ (if w < W then c j * a w j e / W * small G a W i j e else 0) := by
  have ci := ha.nonneg W hW i hi e
  have cj := ha.nonneg W hW j hj e
  have cj' := ha.nonneg w hw j hj e
  have h := hc j hj
  have hu := outer_nn (G := G) (W := W) hc hi hj
  have he := same_nn (j := j) (e := e) ha hW hi
  have hf := small_nn (j := j) (e := e) ha hW hi
  exact ⟨by positivity, by split <;> positivity, by split <;> positivity⟩

include ha hc in
lemma per_nn (hW : W ∈ scales L) (hw : w ∈ scales L) (hi : i ∈ s) (hj : j ∈ s) :
    0 ≤ per G a c W w i j e := by
  obtain ⟨u,v,t⟩ := per_parts (e := e) ha hc hW hw hi hj
  exact add_nonneg (add_nonneg u v) t

end MWISR.Charge
