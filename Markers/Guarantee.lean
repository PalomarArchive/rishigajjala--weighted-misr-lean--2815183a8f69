module

public import Markers.Board
public import RectangleModel

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {s : MWISR.Family} {R : MWISR.Rectangles} {w : MWISR.Values}
  {i j : ℕ} {u : Atom} {a : Scale}
variable {π : Atom → ℝ} {F I : IDSet} {ε : ℝ} {f : Menu}

def positive (s : IDSet) (w : MWISR.Values) := s.filter fun i => 0 < w i

lemma nil_legal (s : IDSet) (R : MWISR.Rectangles) : ∅ ∈ MWISR.packings s R := by
  simp [MWISR.packings]

lemma single_legal (m : i ∈ s) : {i} ∈ MWISR.packings s R := by
  simp [MWISR.packings,m]

lemma legal_sub (p : I ∈ MWISR.packings s R) : I ⊆ s :=
  mem_powerset.mp (mem_filter.mp p).1

lemma legal_positive (p : I ∈ MWISR.packings s R) (w : MWISR.Values) :
    positive I w ∈ MWISR.packings (positive s w) R := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
  · intro i m
    exact mem_filter.mpr ⟨legal_sub p (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  · intro i m j n
    exact (mem_filter.mp p).2 i (mem_filter.mp m).1 j (mem_filter.mp n).1

lemma positive_sum (h : ∀ i ∈ s, 0 ≤ w i) (p : I ⊆ s) :
    (∑ i ∈ positive I w, w i) = ∑ i ∈ I, w i := by
  apply sum_subset (filter_subset _ _)
  intro i m n
  exact le_antisymm (le_of_not_gt (fun k => n (mem_filter.mpr ⟨m,k⟩))) (h _ (p m))

/-- The finite solver, parameterized only by the implementation of local
table entries and the LP prices. No comparison packing is supplied. -/
def runBoard (f : Menu) (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles)
    (w : MWISR.Values) (π : Atom → ℝ) : IDSet :=
  (build s R w π (parameters (tolerance ε) s.card)).solve f

/-- A logarithmic upper bound on the cost of buying the grid suffices.
The constant term accommodates the optional integer-score procedure. -/
def chargeLimit (n : ℕ) : ℝ := max 2097152 ((Nat.clog 2 n + 1 : ℕ) : ℝ)

lemma Scale.Valid.sufficient {n : ℕ} (h : a.Valid n) :
    chargeLimit n ≤ (a.D : ℝ)^3 := by
  have t : Nat.clog 2 n ≤ a.D - 4 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by have := h.room; omega)
  have m : Nat.clog 2 n + 1 ≤ a.D := by have := h.large; omega
  have k : (a.D : ℝ) ≤ (a.D : ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ a.D by linarith [h.dreal])
      (show 1 ≤ 3 by decide)
  exact max_le h.flexible ((Nat.cast_le.mpr m).trans k)

/-- Only coverage and a bound on total price are needed.
The witness for the last property is used in the analysis alone. -/
structure Budget (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) : Prop where
  nonneg : ∀ u ∈ rows s R, 0 ≤ π u
  cover : ∀ i ∈ s, w i ≤ ∑ u ∈ rows s R with i ∈ u, π u
  cheap : ∃ I ∈ MWISR.packings s R, (∑ u ∈ rows s R, π u) ≤ chargeLimit s.card * ∑ i ∈ I, w i

lemma Dual.budget (d : Dual s R w π) (hw : ∀ i ∈ s, 0 < w i) : Budget s R w π := by
  obtain ⟨x,hx,val⟩ := d.primal
  obtain ⟨Y,hy,le⟩ := MWISR.solveWeightedGap s R w x (fun i m => (hw i m).le) hx
  refine ⟨d.nonneg,d.cover,Y,hy,(val.trans le).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_of_le_left (by norm_num))
    (sum_nonneg (fun i mi => (hw i (legal_sub hy mi)).le))

theorem for_prices (hf : MenuCorrect f) (he : 0 < ε)
    (ne : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) (d : Budget s R w π) :
    runBoard f ε s R w π ∈ MWISR.packings s R ∧
    ∀ I ∈ MWISR.packings s R,
      (∑ i ∈ I, w i) / (2+ε) ≤ ∑ i ∈ runBoard f ε s R w π, w i := by
  let A := build s R w π (parameters (tolerance ε) s.card)
  obtain ⟨hp,hq,tune⟩ := choose_tolerance he
  have h : A.Valid := build_valid_prices (scale_valid _ hp hq.le) hw d.nonneg d.cover
  refine ⟨build_packing.mp (solved h hf),?_⟩
  obtain ⟨F,p,best⟩ := exists_max_image (MWISR.packings s R) A.W
    (show (MWISR.packings s R).Nonempty from ⟨_,nil_legal _ _⟩)
  have top : A.best ≤ A.W F := by
    rw [Board.best,dite_eq_left (show A.labels.Nonempty from ne)]
    apply sup'_le
    intro i m
    have q := best {i} (single_legal m)
    simpa only [Board.W,sum_singleton] using q
  have price : A.cloud.total ≤ (A.scale.D:ℝ)^3 * A.W F := by
    obtain ⟨Y,hy,le⟩ := d.cheap
    exact le.trans (mul_le_mul h.scales.sufficient (best _ hy)
      (h.profit (legal_sub hy)) (by positivity))
  have comp := global_approximation h hf (F := F) (build_packing.mpr p) top price he tune.le
  intro I mi
  exact (div_le_div_of_nonneg_right (best _ mi) (by linarith : (0:ℝ) ≤ 2+ε)).trans comp

/-- This proof works for every optimal dual price vector. -/
theorem for_any_dual (hf : MenuCorrect f) (he : 0 < ε)
    (ne : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) (d : Dual s R w π) :
    runBoard f ε s R w π ∈ MWISR.packings s R ∧
    ∀ I ∈ MWISR.packings s R,
      (∑ i ∈ I, w i) / (2+ε) ≤ ∑ i ∈ runBoard f ε s R w π, w i :=
  for_prices hf he ne hw (d.budget hw)

abbrev Engine := IDSet → MWISR.Rectangles → MWISR.Values → Atom → ℝ

def withPrices (engine : Engine) (f : Menu) : MWISR.Algorithm :=
  fun ε s R w =>
    let t := positive s w
    if t.Nonempty then runBoard f ε t R w (engine t R w) else ∅

theorem supplied {engine : Engine} (hf : MenuCorrect f)
    (spec : ∀ {s : IDSet} {R : MWISR.Rectangles} {w : MWISR.Values},
      s.Nonempty → (∀ i ∈ s, 0 < w i) → Budget s R w (engine s R w)) :
    MWISR.Approximation (withPrices engine f) := by
  intro ε he s R w hw
  let t := positive s w
  by_cases ne : t.Nonempty
  · have hp : ∀ i ∈ t, 0 < w i := fun _ m => (mem_filter.mp m).2
    have d := spec (R := R) ne hp
    obtain ⟨p,b⟩ := for_prices hf he ne hp d
    have e1 : withPrices engine f ε s R w = runBoard f ε t R w (engine t R w) := ite_eq_left ne
    rw [e1]
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (legal_sub p) (filter_subset _ _)),
      (mem_filter.mp p).2⟩,?_⟩
    intro I m
    rw [← positive_sum hw (legal_sub m)]
    exact b _ (legal_positive m w)
  · have e1 : withPrices engine f ε s R w = ∅ := ite_eq_right ne
    rw [e1]
    refine ⟨nil_legal _ _,?_⟩
    intro I m
    rw [← positive_sum hw (legal_sub m)]
    have sub := legal_sub (legal_positive m w)
    have e : positive I w = ∅ := not_nonempty_iff_eq_empty.mp
      (fun k => ne (k.mono sub))
    simp [e]

def runAll (f : Menu) : MWISR.Algorithm := withPrices dualPrices f

theorem guarantee (hf : MenuCorrect f) : MWISR.Approximation (runAll f) :=
  supplied hf (fun ne hw => (dualPrices_ok ne (fun i m => (hw i m).le)).budget hw)

end GridMW
