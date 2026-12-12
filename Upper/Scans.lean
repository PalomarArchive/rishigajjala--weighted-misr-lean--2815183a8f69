module

public import Upper.Bands

@[expose] public section

/-!
# Scan counts for the explicit coarse grid

For the greedy routine we count tests of whether an atom belongs to an
inclusive prefix, over all candidate thresholds in every round. In the
hierarchy we add the rank tests and, for each ordered endpoint pair,
one gap test and a scan of the available cut lines. We charge all pairs
even though the construction discards nonpositive intervals first.

These are finite enumeration bounds. They do not count bit operations.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild

variable {α : Type}

def prefixTests (x w : α → ℝ) (c : ℝ) : ℕ → Finset α → ℕ
  | 0, _ => 0
  | n+1, U =>
    let E := eligible x w c U
    (U.image x).card * U.card +
      if h : E.Nonempty then
        prefixTests x w c n (U.filter (fun i => E.min' h < x i))
      else 0

lemma prefix_limit (x w : α → ℝ) (c : ℝ) (n : ℕ) (U : Finset α) :
    prefixTests x w c n U ≤ n * U.card^2 := by
  induction n generalizing U with
  | zero => simp [prefixTests]
  | succ n ih =>
    rw [prefixTests,Nat.succ_mul,add_comm (n * U.card^2)]
    refine Nat.add_le_add (by rw [sq]; exact Nat.mul_le_mul_right _ card_image_le) ?_
    split
    · exact (ih _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_filter_le _ _) _))
    · exact Nat.zero_le _

lemma cubic (x w : α → ℝ) (c : ℝ) (U : Finset α) {m : ℕ} (le : U.card ≤ m) :
    prefixTests x w c U.card U ≤ m^3 := by
  refine (prefix_limit _ _ _ _ _).trans ?_
  rw [pow_succ' m 2]
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left le _)

namespace Axis

def cost (a : Axis) (I : Span) :=
  a.k + prefixTests id (fun _ => 1) (a.step I) (a.interior I).card (a.interior I) +
    (a.edges I).card^2 * ((a.lines I).card+1)

def limit (k m : ℕ) := k + m^3 + (m+2)^2 * (m+1)

def checks (a : Axis) : ℕ → Span → ℕ
  | 0, _ => 0
  | n+1, I => a.cost I + ∑ J ∈ a.children I, checks a n J

variable {a : Axis} {m : ℕ}

lemma cost_le (h : a.Fits) (size : a.G.card ≤ m) (I : Span) : a.cost I ≤ limit a.k m := by
  have num : (a.lines I).card ≤ a.G.card :=
    card_le_card (fun _ p => (h.line_inside p).1)
  exact Nat.add_le_add (Nat.add_le_add_left
      (cubic _ _ _ _ ((card_filter_le _ _).trans size)) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left
      ((edges_count h I).trans (Nat.add_le_add_right size 2)) 2)
      (Nat.succ_le_succ (num.trans size)))

lemma checks_per_visit (h : a.Fits) (size : a.G.card ≤ m) (n : ℕ) (I : Span) :
    a.checks n I ≤ a.visits n I * limit a.k m := by
  induction n generalizing I with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [checks,visits,add_mul,one_mul,sum_mul]
    exact Nat.add_le_add (cost_le h size _) (sum_le_sum (fun J _ => ih J))

theorem checks_limit (h : a.Fits) (size : a.G.card ≤ m) (n : ℕ) (I : Span) :
    a.checks n I ≤ (2*m+1)*limit a.k m :=
  (checks_per_visit h size n I).trans (Nat.mul_le_mul_right _
    ((visits_bound h n I).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)))

end Axis

end GridMW.CoarseBuild

namespace GridMW

open CoarseBuild

variable {A : Board} {B : Trial} {j : ℕ} {Q : Box} {m : ℕ}

def coarseChecks (A : Board) (B : Trial) (j : ℕ) (Q : Box) :=
  let U := A.cloud.inside Q
  let scan := fun x => prefixTests x A.cloud.price (B.cap A.scale j) U.card U
  let a := bandAxis A B j Q
  scan A.cloud.x + scan A.cloud.y + a.checks a.k Q.Y

def coarseLimit (k m : ℕ) :=
  m^3 + m^3 + (2*(m+2)+1) * Axis.limit k (m+2)

lemma coarse_fits (h : A.Valid) (b : B.Valid A) (sm : Small A B j Q) :
    (bandAxis A B j Q).Fits :=
  ⟨(by decide : 2 ≤ 262144).trans h.scales.large,Nat.succ_pos _,
    lt_of_le_of_lt (size h b sm Q.Y A.cloud.y) (capacity h)⟩

lemma anchors_count (h : A.Valid) (b : B.Valid A) (j : ℕ) (Q : Box) (I : Span)
    (x : Atom → ℝ) : (anchors A B j Q I x).card ≤ A.cloud.atoms.card+2 := by
  have price (u) (p : u ∈ A.cloud.inside Q) := h.mass u (mem_filter.mp p).1
  have c := (pick_accurate (x := x) (b.cap_pos h j) price).sub
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_le_card c).trans (card_image_le.trans (card_filter_le _ _))))))

theorem coarse_visits (h : A.Valid) (b : B.Valid A) (sm : Small A B j Q) :
    (bandAxis A B j Q).visits A.scale.k Q.Y ≤ 2*(A.cloud.atoms.card+2)+1 :=
  (Axis.visits_bound (coarse_fits h b sm) _ _).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ (anchors_count h b j Q Q.Y A.cloud.y)))

theorem coarse_bands (h : A.Valid) (b : B.Valid A) (sm : Small A B j Q) :
    (coarseGrid A B j Q).bands.card ≤ 2*(A.cloud.atoms.card+2)+1 :=
  (Axis.branch_count (bandAxis A B j Q) _ _).trans (coarse_visits h b sm)

theorem coarse_checks (h : A.Valid) (b : B.Valid A) (sm : Small A B j Q)
    (size : A.cloud.atoms.card ≤ m) :
    coarseChecks A B j Q ≤ coarseLimit A.scale.k m := by
  have sub : (A.cloud.inside Q).card ≤ m := (card_filter_le _ _).trans size
  have hg : (bandAxis A B j Q).G.card ≤ m+2 :=
    (anchors_count h b j Q Q.Y A.cloud.y).trans (Nat.add_le_add_right size _)
  exact Nat.add_le_add (Nat.add_le_add (cubic _ _ _ _ sub) (cubic _ _ _ _ sub))
    (Axis.checks_limit (coarse_fits h b sm) hg _ _)

end GridMW
