module

public import MWISR.ShareStep

@[expose] public section

/-!
A finite descending construction. Outside the processed scales the shares
are zero. Adding a new smallest scale leaves every previous bill unchanged.
-/
noncomputable section
open Classical Finset
namespace MWISR.ShareProof

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable (G : GeoCert s R m L) (a : Shares) (u : Finset ℕ)

def used (i : ℕ) : ℝ := ∑ v ∈ u, ∑ e : Bool, a v i e

def reserve (m : Mass) (w i : ℕ) : ℝ :=
  (m i : ℝ) - used a (u.filter fun v => w < v) i

structure Stage : Prop where
  absent : ∀ v, v ∉ u → ∀ i e, a v i e = 0
  ready : ∀ v ∈ u, Ready G a v (reserve a u m v)
  cap : ∀ i ∈ s, used a u i ≤ (m i : ℝ)
  full : ∀ i ∈ s, G.removal i ∈ u → used a u i = (m i : ℝ)

variable {G a u} {v w i : ℕ} {b : Shares} {r : Values}

lemma Stage.prior (P : Stage G a u) (v : ℕ) : Prior G a v := by
  by_cases h : v ∈ u
  · exact (P.ready v h).prior
  · refine ⟨?_, ?_⟩
    · intro i _ e
      simp [P.absent v h]
    · intro d j _ _
      simp [GeoCert.load, P.absent v h]

lemma Stage.nonneg (P : Stage G a u) (hi : i ∈ s) : 0 ≤ used a u i :=
  sum_nonneg fun v _ => sum_nonneg fun e _ => (P.prior v).nn i hi e

lemma ready_congr (P : Ready G a v r) (hv : b v = a v) (hp : b (4*v) = a (4*v)) :
    Ready G b v r := by
  refine ⟨prior_congr P.prior hv, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    exact P.zero
  · rw [hv]
    exact P.cap
  · rw [hv]
    exact P.last
  · rw [hv, bill_congr G hp]
    exact P.charge

lemma used_congr (hu : ∀ x ∈ u, w < x) (keep : ∀ x, x ≠ w → b x = a x) (i : ℕ) :
    used b u i = used a u i := by
  refine sum_congr rfl fun x hx => ?_
  rw [keep x (hu x hx).ne']

lemma reserve_congr (hu : ∀ x ∈ u, w < x) (keep : ∀ x, x ≠ w → b x = a x)
    (hv : w ≤ v) :
    reserve b (insert w u) m v = reserve a u m v := by
  funext i
  unfold reserve
  rw [filter_insert, ite_eq_right (not_lt_of_ge hv)]
  rw [used_congr (fun x hx => hu x (mem_filter.mp hx).1) keep i]

lemma grow (P : Stage G a u) (hw : w ∈ scales L) (hu : ∀ x ∈ u, w < x) :
    ∃ b : Shares, Stage G b (insert w u) := by
  let r : Values := fun i => (m i : ℝ) - used a u i
  have hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ (m i : ℝ) :=
    fun i hi => ⟨sub_nonneg.mpr (P.cap i hi), sub_le_self _ (P.nonneg hi)⟩
  obtain ⟨b, keep, Q⟩ := make_row hw (P.prior (4*w)) hr
  have hwu : w ∉ u := fun h => lt_irrefl w (hu w h)
  have step : ∀ i, used b (insert w u) i = (∑ e : Bool, b w i e) + used a u i := by
    intro i
    rw [← used_congr hu keep i]
    unfold used
    rw [sum_insert hwu]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro v hv i e
    have h := mt mem_insert.mpr hv
    rw [keep v (fun hvw => h (Or.inl hvw))]
    exact P.absent v (fun h' => h (Or.inr h')) i e
  · intro v hv
    rcases mem_insert.mp hv with h|h
    · subst v
      rw [reserve_congr hu keep le_rfl]
      have he : reserve a u m w = r := by
        funext i
        unfold reserve
        rw [filter_true_of_mem hu]
      rw [he]
      exact Q
    · have hlt := hu v h
      rw [reserve_congr hu keep hlt.le]
      exact ready_congr (P.ready v h) (keep v hlt.ne') (keep (4*v) (by omega))
  · intro i hi
    rw [step]
    exact (add_le_add_left (Q.cap i hi) _).trans_eq (sub_add_cancel _ _)
  · intro i hi h
    rw [step]
    rcases mem_insert.mp h with he|hv
    · rw [Q.last i hi he]
      exact sub_add_cancel _ _
    · have hlt := hu (G.removal i) hv
      simp [Q.zero i hi hlt, P.full i hi hv]

lemma construct (G : GeoCert s R m L) (u : Finset ℕ) (h : u ⊆ scales L) :
    ∃ a : Shares, Stage G a u := by
  induction u using Finset.induction_on_min with
  | empty =>
    refine ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · simp
    · simp [used]
    · simp
  | insert w u hu ih =>
    obtain ⟨a, P⟩ := ih ((subset_insert w u).trans h)
    exact grow P (h (mem_insert_self w u)) hu

end MWISR.ShareProof
