module

public import Counting.Progress

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Points

variable {A : Instance} {u : Atom} {L : List Atom} {i j k n : ℕ} {x : MWISR.Values}

lemma Ready.stop (a : Ready A) (p : Opt A x) :
    A.energy A.run = 0 ∧ A.run.length ≤ 3*A.n*periods A x :=
  a.fixed (a.period_pos p) (a.progress p) (a.period_max p)

lemma Ready.point_price (a : Ready A) (u : Atom) : 0 ≤ A.price u :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) a.top.le) (sq_nonneg _)

lemma subtotal (A : Instance) (S : Finset Atom) :
    (∑ u ∈ S, A.price u) =
      ((∑ u ∈ S, A.run.count u):ℕ) * A.W / (A.n:ℝ)^2 := by
  rw [Nat.cast_sum,sum_mul,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl (fun u _ => div_eq_mul_inv _ _)

lemma Ready.cover (a : Ready A) (p : Opt A x) (m : i ∈ A.s) :
    A.w i ≤ ∑ u ∈ A.V with i ∈ u, A.price u := by
  rw [subtotal]
  have sat := (a.done _).mp (a.stop p).1 i m
  have h : (A.n:ℝ)*A.need i ≤ A.seen A.run i := by exact_mod_cast sat
  have q := a.need_iff (i := i) |>.mp (le_refl (A.need i))
  apply (le_div_iff₀ (pow_pos a.sizeR 2)).mpr
  change A.w i * (A.n:ℝ)^2 ≤ (A.seen A.run i:ℝ)*A.W
  linarith only [mul_le_mul_of_nonneg_left q a.sizeR.le,mul_le_mul_of_nonneg_right h a.top.le]

theorem Ready.total (a : Ready A) (p : Opt A x) :
    (∑ u ∈ A.V, A.price u) ≤ 6*value A x+9*A.W := by
  rw [subtotal,Instance.run,a.count]
  have n : (1:ℝ) ≤ A.n := by exact_mod_cast a.size
  have cost : (A.run.length : ℝ) ≤ 3*A.n*(periods A x:ℝ) := by
    exact_mod_cast (a.stop p).2
  have ceil : ((periods A x):ℝ) ≤ 2*(A.n:ℝ) * (value A x + A.W) / A.W + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg
      (mul_nonneg (by positivity) (add_nonneg (a.nn p) a.top.le)) a.top.le)).le
  have q := mul_le_mul_of_nonneg_right ceil a.top.le
  rw [add_mul,div_mul_cancel₀ _ a.top.ne',one_mul] at q
  have u := mul_le_mul_of_nonneg_right cost a.top.le
  have v := mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ 3*A.n by positivity)
  have z : (A.n:ℝ)*A.W ≤ (A.n:ℝ)^2*A.W :=
    mul_le_mul_of_nonneg_right (by nlinarith only [n]) a.top.le
  apply (div_le_iff₀ (pow_pos a.sizeR 2)).mpr
  change (A.run.length:ℝ)*A.W ≤ _
  linarith only [u,v,z]

lemma Ready.cheap (a : Ready A) (p : Opt A x) :
    ∃ I ∈ MWISR.packings A.s A.R, (∑ u ∈ A.V, A.price u) ≤ 2097152 * ∑ i ∈ I, A.w i := by
  obtain ⟨I,m,b⟩ := exists_max_image (MWISR.packings A.s A.R) (fun I => ∑ i ∈ I, A.w i)
    (show (MWISR.packings A.s A.R).Nonempty from ⟨_,nil_legal _ _⟩)
  have w : A.W ≤ ∑ i ∈ I, A.w i := by
    rw [Instance.W,dite_eq_left a.ne]
    refine sup'_le _ _ ?_
    intro i mi
    simpa using b _ (single_legal mi)
  obtain ⟨Y,my,le⟩ := MWISR.solveWeightedGap A.s A.R A.w x
    (fun i hi => (a.pos i hi).le) p.1
  have scale : value A x ≤ 262144*∑ i ∈ I, A.w i :=
    le.trans (mul_le_mul_of_nonneg_left (b _ my) (by norm_num))
  exact ⟨I,m,by linarith only [a.total p,scale,w,a.top]⟩

def prices : Engine := fun s R w => (Instance.mk s R w).price

/-- The LP is used only in this proof. The actual grid uses integer scores. -/
theorem feasible {s : IDSet} {R : MWISR.Rectangles} {w : MWISR.Values}
    (ne : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) : Budget s R w (prices s R w) := by
  let A := Instance.mk s R w
  have a : Ready A := ⟨ne,hw⟩
  obtain ⟨x,hx⟩ := MWISR.PackingLP.exists_optimal s R w
  obtain ⟨I,m,le⟩ := a.cheap hx
  refine ⟨fun u _ => a.point_price u,fun _ m => a.cover hx m,I,m,?_⟩
  exact le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (sum_nonneg (fun _ h => (hw _ (legal_sub m h)).le)))

end Points

end GridMW
