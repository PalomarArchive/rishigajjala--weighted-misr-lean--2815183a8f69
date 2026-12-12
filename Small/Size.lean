module

public import Small.Solution

@[expose] public section

/-!
# Explicit enumeration bounds for short lists

Let L be the bit length of twice one plus the number of labels. The
number of trials is at most 2^(50 A L³), and the entire recursive call
count is at most 2^(104 A L⁴), where A is linear in the rounded reciprocal
tolerance for fixed rank bound. Within a node, each trial has at most
one component per label. Window tabulation and incremental merging use
lists of polynomial size. These are enumeration bounds, not bit costs.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

variable {B : Problem} {V S U : Ids} {θ : ℝ} {J : ℕ}

def rate (B : Problem) (θ : ℝ) := coefficient (4*8^B.d) * (⌈1/θ⌉₊ + 1)

theorem rate_pos (B : Problem) (θ : ℝ) : 0 < rate B θ := by
  have h : 0 < coefficient (4*8^B.d) :=
    coefficient_pos (by change 0 < 4*8^B.d; positivity)
  exact Nat.mul_pos h (Nat.succ_pos _)

theorem bits_pos (V : Ids) : 0 < bits V := Nat.succ_pos _

theorem bits_mono (s : V ⊆ S) : bits V ≤ bits S := by
  apply Nat.add_le_add_right _ 1
  have h := card_le_card s
  exact (Nat.le_log2 (by omega : 2*(S.card+1) ≠ 0)).mpr
    ((Nat.log2_self_le (by omega : 2*(V.card+1) ≠ 0)).trans (by omega))

theorem divisor_cap (V : Ids) (θ : ℝ) :
    divisor V θ ≤ 2 * bits V * (⌈1/θ⌉₊ + 1) := by
  have d : 2 ≤ depth V := by unfold depth; have := bits_pos V; omega
  have u : ⌈(depth V:ℝ)/θ⌉₊ ≤ depth V * ⌈1/θ⌉₊ := by
    rw [Nat.ceil_le,Nat.cast_mul,← mul_one_div]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  change divisor V θ ≤ depth V * _
  rw [Nat.mul_succ]
  exact Nat.add_le_add u d

theorem trial_size_bound (B : Problem) (V : Ids) (θ : ℝ) :
    (plan B V θ).budget ≤ 10 * rate B θ * bits V ^ 2 := by
  have e : 4 * bits V + 1 ≤ 5 * bits V := by have := bits_pos V; omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (divisor_cap V θ)) e).trans
  unfold rate
  exact le_of_eq (by ring)

private theorem add_one_pow (n : ℕ) : 2^n+1 ≤ 2^(n+1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem trial_count_bound (B : Problem) (V : Ids) (θ : ℝ) :
    (plan B V θ).menu.card ≤ 2 ^ (50 * rate B θ * bits V ^ 3) := by
  let p := plan B V θ
  have e : p.h+1 ≤ 5*bits V := by
    change 4 * bits V + 1 ≤ 5 * bits V
    have := bits_pos V
    omega
  apply p.menu_card.trans
  apply (Nat.pow_le_pow_left (add_one_pow _) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul e (trial_size_bound B V θ)).trans
  exact le_of_eq (by ring)

theorem trial_size {A T : Finset Box} {k : ℕ} (h : T ∈ trials A k) : T.card ≤ k := by
  induction k generalizing T with
  | zero =>
    rw [trials,mem_singleton] at h
    simp [h]
  | succ k ih =>
    rw [trials] at h
    rcases mem_union.mp h with h | h
    · obtain ⟨⟨R,Y⟩,hy,rfl⟩ := mem_image.mp h
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (mem_product.mp hy).2))
    exact (ih h).trans (Nat.le_succ _)

theorem recursion_bound (B : Problem) (V : Ids) (θ : ℝ) :
    calls (plan B V θ) (depth V) V ≤ 2 ^ (104 * rate B θ * bits V ^ 4) := by
  let A := rate B θ
  let L := bits V
  have hA : 0 < A := rate_pos B θ
  have hL : 0 < L := bits_pos V
  have small : V.card ≤ 2^L := (le_trans (by omega) (bits_bound V))
  have one : L ≤ A * L^3 := by
    calc
      L = L^1 := (pow_one _).symm
      _ ≤ L^3 := Nat.pow_le_pow_right hL (by decide)
      _ ≤ A * L^3 := Nat.le_mul_of_pos_left _ hA
  have growth : 1 + (plan B V θ).menu.card * V.card ≤ 2 ^ (52*A*L^3) := by
    apply (Nat.add_le_add_left (Nat.mul_le_mul (trial_count_bound B V θ) small) 1).trans
    rw [← pow_add,Nat.add_comm]
    apply (add_one_pow _).trans
    apply Nat.pow_le_pow_right (by decide)
    change 50*A*L^3 + L + 1 ≤ 52*A*L^3
    rw [Nat.mul_assoc,Nat.mul_assoc 52]
    omega
  apply (calls_bound _ _ (Subset.refl V)).trans
  apply (Nat.pow_le_pow_left growth _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change 52*A*L^3 * (2*L) ≤ 104*A*L^4
  exact le_of_eq (by ring)

def callCount (B : Problem) (θ : ℝ) (S : Ids) : ℕ :=
  let V := live B S
  calls (plan B V θ) (depth V) V

theorem callCount_bound (B : Problem) (θ : ℝ) (S : Ids) :
    callCount B θ S ≤ 2 ^ (104 * rate B θ * bits S ^ 4) :=
  (recursion_bound B (live B S) θ).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits_mono (live_sub _ _)) _)))

theorem compute_card (θ : ℝ) (s : S ⊆ U) (b : ∀ i ∈ U, ∀ q, B.w q i ≤ J) :
    (compute B θ S).card ≤ (U.card * J + 1)^2 :=
  search_card _ _ ((live_sub _ _).trans s) b

/-- Each smaller stage of trial generation has at most as many
distinct lists as the final stage. -/
theorem trial_stage_card (B : Problem) (V : Ids) (θ : ℝ) {j : ℕ}
    (s : j ≤ (plan B V θ).budget) :
    (trials (boxes B.Q (coords B V)) j).card ≤ 2 ^ (50 * rate B θ * bits V ^ 3) := by
  have monotone (A : Finset Box) {j k : ℕ} (h : j ≤ k) : trials A j ⊆ trials A k := by
    induction h with
    | refl => exact Subset.refl _
    | step _ ih => exact ih.trans subset_union_right
  exact (card_le_card (monotone _ s)).trans (trial_count_bound _ _ _)

/-- A table round and the alternatives considered for a single entry.
The table on W uses W.card + 1 rounds and is run once per base guess. -/
theorem table_bounds (B : Problem) (s : V ⊆ U) (n : ℕ) (t : Window) :
    let G := coords B U
    let A := Table.build B V G n
    A.card ≤ 16 * (U.card+1)^4 ∧ (Table.options B V G A t).card ≤ 5 * (U.card+1) := by
  constructor
  · apply (Table.build_card _ _ _ _).trans
    rw [windows_card]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (coords_card B U false) 2)
      (Nat.pow_le_pow_left (coords_card B U true) 2)).trans
    exact le_of_eq (by ring)
  apply (Table.options_card _ _ _ _ _).trans
  have l := card_le_card s
  have x := coords_card B U false
  have y := coords_card B U true
  omega

/-- Pair enumeration before retaining totals at any intermediate merge. -/
theorem merge_bound {p : Plan B} {C : Ids} {L : List Ids} (n : ℕ)
    (pair : (C :: L).Pairwise (Separate B)) (s : cover (C :: L) ⊆ U)
    (b : ∀ i ∈ U, ∀ q, B.w q i ≤ J) :
    ((search p n C) ×ˢ (combine B (search p n) L)).card ≤ (U.card * J + 1)^4 := by
  rw [card_product]
  rw [cover_cons] at s
  have x := search_card p n (subset_union_left.trans s) b
  have y := combine_card (search_legal p n) (List.pairwise_cons.mp pair).2
    (subset_union_right.trans s) b
  apply (Nat.mul_le_mul x y).trans
  rw [← pow_add]

theorem parts_nodup (B : Problem) (V : Ids) (T : Finset Box) :
    (parts B V T).Nodup := nodup_toList _

end Short
