module

public import Bands.Endpoints

@[expose] public section

/-!
# A local accounting proof of the box count

At an invocation with t median tests still available and r levels of bands,
the potential is
  1 + x + D r y + (4 D² t + 2 D r) c.
Here x,y count original endpoints of fragments strictly inside on that axis,
and c counts original corners strictly inside on both axes. This accounts for
every omitted or protected leaf and every horizontal cut box, without tracing
the histories of individual fragments.
-/
noncomputable section
open Classical Finset CutCount
namespace Bands

def weightC (D t r : ℕ) := 4 * D^2 * t + 2 * D * r

def charge (B : Problem) (t : ℕ) (P : Box) :=
  1 + (xt B P).card + B.D * B.rank P.Y * (yt B P).card +
    weightC B.D t (B.rank P.Y) * (ct B P).card

def fuel (B : Problem) (t : ℕ) (P : Box) :=
  t + B.rank P.Y + (xt B P).card

/-- There is room for each successive halving of the remaining corners
and for one median test per remaining band level. -/
structure Room (B : Problem) (P : Box) (t : ℕ) : Prop where
  height : B.rank P.Y ≤ t
  count : (ct B P).card < 2^(t - B.rank P.Y)

variable {B : Problem} {P Q : Box} {C : Finset Box} {t r : ℕ}

lemma charge_pos (B : Problem) (t : ℕ) (P : Box) : 1 ≤ charge B t P := by
  unfold charge
  omega

lemma Valid.room_root (v : Valid B) : Room B B.Q (2 * B.D) := by
  have h := v.root.rank_le v
  refine ⟨by omega, lt_of_le_of_lt (ct_bound _ _) (lt_of_lt_of_le v.room ?_)⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Room.weaken (h : Room B P t) : Room B P (t+1) := by
  refine ⟨h.height.trans (Nat.le_succ t),h.count.trans_le ?_⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Room.sub (h : Room B P t) (m : Q.within P) (e : Q.Y = P.Y) :
    Room B Q t := by
  refine ⟨e.symm ▸ h.height,?_⟩
  rw [e]
  exact lt_of_le_of_lt (card_le_card (ct_mono m)) h.count

lemma Room.descend (h : Room B P (t+1)) (m : Q.within P)
    (less : B.rank Q.Y < B.rank P.Y) : Room B Q t := by
  have := h.height
  refine ⟨by omega,lt_of_le_of_lt (card_le_card (ct_mono m)) (h.count.trans_le ?_)⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Room.spare (h : Room B P t) (some : (ct B P).Nonempty) :
    B.rank P.Y < t := by
  by_contra! hf
  have eq : t - B.rank P.Y = 0 := by omega
  have small := h.count
  rw [eq,pow_zero] at small
  exact Nat.not_lt_of_le (card_pos.mpr some) small

lemma Room.half (h : Room B P (t+1)) (some : (ct B P).Nonempty)
    (e : Q.Y = P.Y) (half : 2 * (ct B Q).card ≤ (ct B P).card) : Room B Q t := by
  have := h.spare some
  have h' := h.count
  rw [show t+1-B.rank P.Y = t-B.rank P.Y+1 by omega,pow_succ] at h'
  constructor <;> rw [e] <;> omega

lemma fuel_med (B : Problem) (t : ℕ) (sub : Q.within P) (same : Q.Y = P.Y) :
    fuel B t Q < fuel B (t+1) P := by
  have := card_le_card (xt_mono (B := B) sub)
  unfold fuel
  rw [same]
  omega

lemma fuel_hor (sub : Q.within P) (h : B.rank Q.Y < B.rank P.Y) (t : ℕ) :
    fuel B t Q < fuel B t P := by
  have := card_le_card (xt_mono (B := B) sub)
  unfold fuel
  omega

lemma charge_sum (B : Problem) (t : ℕ) (C : Finset Box)
    (le : ∀ Q ∈ C, B.rank Q.Y ≤ r) :
    (∑ Q ∈ C, charge B t Q) ≤
      C.card + (∑ Q ∈ C, (xt B Q).card) +
        B.D*r*(∑ Q ∈ C, (yt B Q).card) +
        weightC B.D t r*(∑ Q ∈ C, (ct B Q).card) := by
  calc
    _ ≤ ∑ Q ∈ C, (1 + (xt B Q).card + B.D*r*(yt B Q).card +
        weightC B.D t r*(ct B Q).card) := by
      apply sum_le_sum
      intro Q hQ
      unfold charge weightC
      have := le Q hQ
      gcongr
    _ = _ := by simp [sum_add_distrib, mul_sum]

lemma charge_peel (pcs : Pieces P C) (same : ∀ Q ∈ C, Q.Y = P.Y)
    (cnt : C.card ≤ 2)
    (xs : (∑ Q ∈ C, (xt B Q).card) < (xt B P).card)
    (ys : (∑ Q ∈ C, (yt B Q).card) ≤ (yt B P).card)
    (t : ℕ) : (∑ Q ∈ C, charge B t Q) ≤ charge B t P := by
  apply (charge_sum B t C (r := B.rank P.Y)
    (fun Q hQ => le_of_eq (congrArg B.rank (same _ hQ)))).trans
  exact add_le_add (add_le_add (by omega) (Nat.mul_le_mul_left _ ys))
    (Nat.mul_le_mul_left _ (pcs.corners B))

lemma charge_median (v : Valid B) (site : Site B P)
    (pcs : Pieces P C) (same : ∀ Q ∈ C, Q.Y = P.Y)
    (cnt : C.card ≤ 3) (clear : ClearX B P) (some : (ct B P).Nonempty) (t : ℕ) :
    (∑ Q ∈ C, charge B t Q) ≤ charge B (t+1) P := by
  have ys : (∑ Q ∈ C, (yt B Q).card) ≤ 3*(ct B P).card := by
    calc
      _ ≤ ∑ _Q ∈ C, (ct B P).card := sum_le_sum fun Q hQ =>
        (card_le_card (yt_mono (pcs.sub _ hQ))).trans (yt_le_c clear)
      _ = C.card * (ct B P).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ cnt
  have dr : B.D * B.rank P.Y ≤ B.D^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (site.rank_le v)
  have big : 2 ≤ B.D^2 * (ct B P).card := by
    have l := v.large
    have cs : 1 ≤ (ct B P).card := card_pos.mpr some
    calc
      _ ≤ 2^2*1 := by decide
      _ ≤ _ := by gcongr; omega
  calc
    _ ≤ _ := charge_sum B t C (r := B.rank P.Y)
      (fun Q hQ => le_of_eq (congrArg B.rank (same _ hQ)))
    _ ≤ 3 + (xt B P).card + B.D^2 * (3*(ct B P).card) +
        weightC B.D t (B.rank P.Y) * (ct B P).card :=
      add_le_add (add_le_add (add_le_add cnt (pcs.xs B same)) (Nat.mul_le_mul dr ys))
        (Nat.mul_le_mul_left _ (pcs.corners B))
    _ ≤ _ := by
      unfold charge weightC
      linarith only [big, Nat.zero_le (B.D * B.rank P.Y * (yt B P).card)]

lemma charge_horizontal (pcs : Pieces P C) (same : ∀ Q ∈ C, Q.X = P.X)
    (cnt : C.card ≤ B.D) (clear : ClearY B P)
    (ypos : 0 < (yt B P).card) (rp : 0 < B.rank P.Y)
    (desc : ∀ Q ∈ C, B.rank Q.Y < B.rank P.Y) (t : ℕ) :
    (∑ Q ∈ C, charge B t Q) + 1 ≤ charge B t P := by
  let r := B.rank P.Y - 1
  have eq : B.rank P.Y = r+1 := by unfold r; omega
  have xs : (∑ Q ∈ C, (xt B Q).card) ≤ B.D*(ct B P).card := by
    calc
      _ ≤ ∑ _Q ∈ C, (ct B P).card := sum_le_sum fun Q hQ =>
        (card_le_card (xt_mono (pcs.sub _ hQ))).trans (xt_le_c clear)
      _ = C.card * (ct B P).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ cnt
  have lower : B.D ≤ B.D * (yt B P).card := Nat.le_mul_of_pos_right _ ypos
  calc
    _ ≤ _ := Nat.add_le_add_right (charge_sum B t C (r := r) (by
      intro Q hQ
      have := desc Q hQ
      omega)) 1
    _ ≤ B.D + B.D*(ct B P).card + B.D*r*(yt B P).card +
        weightC B.D t r * (ct B P).card + 1 :=
      Nat.add_le_add_right (add_le_add (add_le_add (add_le_add cnt xs)
        (Nat.mul_le_mul_left _ (pcs.ys B same))) (Nat.mul_le_mul_left _ (pcs.corners B))) 1
    _ ≤ _ := by
      unfold charge weightC
      rw [eq]
      linarith only [lower, Nat.zero_le (xt B P).card, Nat.zero_le (B.D * (ct B P).card)]

lemma charge_root (v : Valid B) : charge B (2*B.D) B.Q ≤ B.heavy.card * B.D^4 := by
  have h : 1 ≤ B.heavy.card := card_pos.mpr v.present
  have rd := v.root.rank_le v
  have d : 1 ≤ B.D := v.Dpos
  have p1 : B.heavy.card ≤ B.heavy.card * B.D^3 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have p2 : B.heavy.card * B.D^2 ≤ B.heavy.card * B.D^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right d (by decide))
  have p3 : B.heavy.card * B.D^3 * 45 ≤ B.heavy.card * B.D^3 * B.D :=
    Nat.mul_le_mul_left _ ((by decide : 45 ≤ 262144).trans v.large)
  calc
    _ ≤ 1 + 2*B.heavy.card + B.D*B.D*(2*B.heavy.card) +
        weightC B.D (2*B.D) B.D * (4*B.heavy.card) := by
      unfold charge weightC
      exact add_le_add (add_le_add (add_le_add le_rfl (xt_bound _ _))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ rd) (yt_bound _ _)))
        (Nat.mul_le_mul (add_le_add le_rfl (Nat.mul_le_mul_left _ rd)) (ct_bound _ _))
    _ ≤ _ := by
      unfold weightC
      linarith only [h,p1,p2,p3]

end Bands
