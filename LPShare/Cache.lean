module

public import LPShare.Solution

@[expose] public section

/-!
# A finite allocation table

The functional description can be evaluated with each previous portion
materialized exactly once. Each update constructs only the new row, reading
the previous finite table. The recurrence has one smaller subproblem and
the resulting table has at most two entries per scale and input label.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPShare
open ShareProof
set_option autoImplicit false
variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable {G : GeoCert s R m L} {a : Shares} {w v i : ℕ} {u : Finset ℕ} {r : Values}

abbrev Index := ℕ × ℕ × Bool
abbrev Store := Finset (Index × ℝ)

/-- A finite linear scan, defaulting to zero on absent indices. -/
def read (T : Store) : Shares :=
  fun v i d => ∑ x ∈ T, if x.1 = (v,i,d) then x.2 else 0

def table (s : Family) (u : Finset ℕ) (a : Shares) : Store :=
  (u ×ˢ (s ×ˢ (univ : Finset Bool))).image fun k => (k,a k.1 k.2.1 k.2.2)

/-- Materialize only the row at `w`, without recomputing any previous row. -/
def push (G : GeoCert s R m L) (u : Finset ℕ) (w : ℕ) (T : Store) : Store :=
  T ∪ table s {w} (step G u w (read T))

def memo (G : GeoCert s R m L) (u : Finset ℕ) : Store :=
  if h : u.Nonempty then
    let w := u.min' h
    let v := u.erase w
    let T := memo G v
    push G v w T
  else ∅
termination_by u.card
decreasing_by exact card_erase_lt_of_mem (min'_mem u h)

def stored (G : GeoCert s R m L) : Store := memo G (scales L)

theorem mem_table {d : Bool} {x : ℝ} :
    ((v,i,d),x) ∈ table s u a ↔ v ∈ u ∧ i ∈ s ∧ x = a v i d := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    have he : k = (v,i,d) := congrArg Prod.fst e
    subst k
    exact ⟨(mem_product.mp hk).1,(mem_product.mp (mem_product.mp hk).2).1,
      (congrArg Prod.snd e).symm⟩
  · rintro ⟨hv,hi,rfl⟩
    exact mem_image.mpr ⟨(v,i,d),mem_product.mpr ⟨hv,mem_product.mpr ⟨hi,mem_univ _⟩⟩,rfl⟩

theorem read_table (s : Family) (u : Finset ℕ) (a : Shares)
    (h : ∀ v i d, v ∉ u ∨ i ∉ s → a v i d = 0) :
    read (table s u a) = a := by
  funext v i d
  unfold read table
  rw [sum_image (fun _ _ _ _ e => congrArg Prod.fst e)]
  by_cases hv : v ∈ u ∧ i ∈ s
  · have hk : (v,i,d) ∈ u ×ˢ (s ×ˢ (univ : Finset Bool)) :=
      mem_product.mpr ⟨hv.1,mem_product.mpr ⟨hv.2,mem_univ _⟩⟩
    rw [sum_eq_single_of_mem _ hk (fun k _ e => ite_eq_right e),ite_eq_left rfl]
  · rw [h v i d (by tauto)]
    apply sum_eq_zero
    intro k hk
    refine ite_eq_right fun e => hv ?_
    change k = (v,i,d) at e
    subst k
    exact ⟨(mem_product.mp hk).1,(mem_product.mp (mem_product.mp hk).2).1⟩

theorem descend_zero (G : GeoCert s R m L) (u : Finset ℕ) (v i : ℕ) (d : Bool)
    (h : v ∉ u ∨ i ∉ s) : descend G u v i d = 0 := by
  induction u using Finset.induction_on_min with
  | empty => rw [descend_empty]
  | insert w u hu ih =>
    rw [descend_insert G hu]
    by_cases hv : v = w
    · subst v
      have hi := h.resolve_left (not_not.mpr (mem_insert_self _ _))
      simp [step,row,hi]
    · rw [step,row_keep _ _ _ _ _ hv]
      exact ih (h.imp_left fun v e => v (mem_insert_of_mem e))

theorem memo_insert (G : GeoCert s R m L) (hu : ∀ v ∈ u, w < v) :
    memo G (insert w u) = push G u w (memo G u) := by
  have h := insert_nonempty w u
  have hwu : w ∉ u := fun hw => lt_irrefl _ (hu _ hw)
  have hm : (insert w u).min' h = w := by
    apply le_antisymm (min'_le _ _ (mem_insert_self w u))
    apply le_min'
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    exact (hu _ hx).le
  rw [memo,dite_eq_left h]
  simp only [hm,erase_insert hwu]

theorem memo_eq (G : GeoCert s R m L) (u : Finset ℕ) :
    memo G u = table s u (descend G u) := by
  induction u using Finset.induction_on_min with
  | empty => rw [memo]; simp [table]
  | insert w u hu ih =>
    have hwu : w ∉ u := fun hw => lt_irrefl _ (hu _ hw)
    rw [memo_insert G hu,descend_insert G hu,ih,push,read_table _ _ _ (descend_zero G u)]
    ext ⟨⟨v,i,d⟩,x⟩
    rw [mem_union,mem_table,mem_table,mem_table]
    by_cases hv : v = w
    · subst v
      simp [hwu]
    · simp [hv,step,row_keep _ _ _ _ _ hv]

theorem read_stored (G : GeoCert s R m L) : read (stored G) = allocate G := by
  rw [stored,memo_eq,read_table _ _ _ (descend_zero G _)]
  rfl

theorem stored_card (G : GeoCert s R m L) :
    (stored G).card ≤ 2 * (L+1) * s.card := by
  rw [stored,memo_eq,table]
  apply card_image_le.trans
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  have h : (scales L).card ≤ L+1 := card_image_le.trans (le_of_eq (card_range _))
  exact (Nat.mul_le_mul_right _ h).trans (by ring_nf; exact le_rfl)

end MWISR.LPShare
