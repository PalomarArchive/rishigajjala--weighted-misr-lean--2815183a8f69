module

public import LPShare.Row

@[expose] public section

/-!
# Allocation at all scales

`descend G u` first executes the algorithm on the scales larger than the
minimum of `u`, then processes that minimum. Only the former table is read
in each update, including in the calculation of the available mass. The
invariant is `ShareProof.Stage` on exactly the processed set of scales.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
open ShareProof
set_option autoImplicit false
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {w v i : ℕ} {u : Finset ℕ} {r : Values}

/-- Append one scale below all the currently processed scales. -/
def step (G : GeoCert s R m L) (u : Finset ℕ) (w : ℕ) (a : Shares) : Shares :=
  row G a w (fun i => (m i : ℝ) - used a u i)

/-- Recursive description of one descending pass on a finite set of scales. -/
def descend (G : GeoCert s R m L) (u : Finset ℕ) : Shares :=
  if h : u.Nonempty then
    let w := u.min' h
    let v := u.erase w
    let a := descend G v
    step G v w a
  else fun _ _ _ => 0
termination_by u.card
decreasing_by exact card_erase_lt_of_mem (min'_mem u h)

/-- The complete allocation for the input geometric certificate. -/
def allocate (G : GeoCert s R m L) : Shares := descend G (scales L)

@[simp] theorem descend_empty (G : GeoCert s R m L) :
    descend G ∅ = fun _ _ _ => 0 := by
  rw [descend]
  simp

theorem descend_insert (G : GeoCert s R m L) (hu : ∀ v ∈ u, w < v) :
    descend G (insert w u) = step G u w (descend G u) := by
  have h := insert_nonempty w u
  have hwu : w ∉ u := fun hw => lt_irrefl _ (hu _ hw)
  have hm : (insert w u).min' h = w := by
    apply le_antisymm (min'_le _ _ (mem_insert_self w u))
    apply le_min'
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    exact (hu _ hx).le
  rw [descend, dite_eq_left h]
  simp only [hm,erase_insert hwu]

theorem step_ok (P : Stage G a u) (hw : w ∈ scales L) (hu : ∀ x ∈ u, w < x) :
    Stage G (step G u w a) (insert w u) := by
  let r : Values := fun i => (m i : ℝ) - used a u i
  have hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ (m i : ℝ) :=
    fun i hi => ⟨sub_nonneg.mpr (P.cap i hi), sub_le_self _ (P.nonneg hi)⟩
  let b := row G a w r
  have keep : ∀ v, v ≠ w → b v = a v := row_keep _ _ _ _
  change Stage G b (insert w u)
  have Q : Ready G b w r := row_ready hw (P.prior (4*w)) hr
  have hwu : w ∉ u := fun h => lt_irrefl w (hu w h)
  have updated : ∀ i, used b (insert w u) i = (∑ e : Bool, b w i e) + used a u i := by
    intro i
    rw [← used_congr hu keep i]
    unfold used
    rw [sum_insert hwu]
  refine ⟨?_, ?_, ?_, ?_⟩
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
    rw [updated]
    exact (add_le_add_left (Q.cap i hi) _).trans_eq (sub_add_cancel _ _)
  · intro i hi h
    rw [updated]
    rcases mem_insert.mp h with he|hv
    · rw [Q.last i hi he]
      exact sub_add_cancel _ _
    · have hlt := hu (G.removal i) hv
      simp [Q.zero i hi hlt, P.full i hi hv]

theorem descend_ok (G : GeoCert s R m L) (u : Finset ℕ) (h : u ⊆ scales L) :
    Stage G (descend G u) u := by
  induction u using Finset.induction_on_min with
  | empty =>
    rw [descend_empty]
    refine ⟨fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · simp
    · simp [used]
    · simp
  | insert w u hu ih =>
    rw [descend_insert G hu]
    exact step_ok (ih ((subset_insert w u).trans h)) (h (mem_insert_self w u)) hu

theorem allocate_ok (G : GeoCert s R m L) : SharesOK G (allocate G) := by
  have P := descend_ok G (scales L) (Finset.Subset.refl _)
  exact ⟨fun w hw => (P.ready w hw).prior.nn,
    fun w hw => (P.ready w hw).zero, fun i hi => P.full i hi (G.removal_mem i hi),
    fun w hw => (P.ready w hw).prior.bound, fun _ hi => payment_total P hi⟩

end MWISR.LPShare
