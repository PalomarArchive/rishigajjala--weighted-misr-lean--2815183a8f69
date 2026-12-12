module

public import Global.Basic
public import LPResult

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-- The finite list of cliques at pairs of starts. Its size is at most n². -/
def pointOf (R : MWISR.Rectangles) (ij : ℕ × ℕ) : MWISR.Point :=
  ((R ij.1).X.lo,(R ij.2).Y.lo)
def cliqueAt (s : IDSet) (R : MWISR.Rectangles) (p : MWISR.Point) :=
  s.filter fun i => (R i).Hit p
def rows (s : IDSet) (R : MWISR.Rectangles) :=
  (s ×ˢ s).image fun ij => cliqueAt s R (pointOf R ij)

def witness (s : IDSet) (R : MWISR.Rectangles) (u : Atom) :=
  if e : ∃ ij ∈ s ×ˢ s, cliqueAt s R (pointOf R ij) = u then
    pointOf R e.choose else (0,0)

variable {s : MWISR.Family} {R : MWISR.Rectangles} {w : MWISR.Values}
  {i j : ℕ} {u : Atom} {a : Scale}

lemma rows_card (s : IDSet) (R : MWISR.Rectangles) : (rows s R).card ≤ s.card^2 :=
  card_image_le.trans (by rw [card_product,sq])

lemma witness_spec (hu : u ∈ rows s R) : cliqueAt s R (witness s R u) = u := by
  have e := mem_image.mp hu
  rw [witness,dite_eq_left e]
  exact e.choose_spec.2

lemma rows_sub (hu : u ∈ rows s R) : u ⊆ s := by
  rw [← witness_spec hu]
  exact filter_subset _ _

lemma point_max (p : MWISR.Point) (non : (cliqueAt s R p).Nonempty) :
    ∃ u ∈ rows s R, cliqueAt s R p ⊆ u := by
  obtain ⟨x,mx,hx⟩ := exists_max_image _ (fun i => (R i).X.lo) non
  obtain ⟨y,my,hy⟩ := exists_max_image _ (fun i => (R i).Y.lo) non
  obtain ⟨sx,ax⟩ := mem_filter.mp mx
  obtain ⟨sy,ay⟩ := mem_filter.mp my
  refine ⟨_,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨sx,sy⟩,rfl⟩,?_⟩
  intro i hi
  obtain ⟨si,hxy⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨si,⟨hx i hi,ax.1.1.trans hxy.1.2⟩,
    hy i hi,ay.2.1.trans hxy.2.2⟩

lemma scaling {c : MWISR.Values} {L : ℝ}
    (pos : 0 < L) (nc : ∀ i ∈ s, 0 ≤ c i)
    (upper : ∀ u ∈ rows s R, (∑ i ∈ u, c i) ≤ L) :
    MWISR.Feas s R (fun i => c i / L) := by
  refine ⟨fun _ mi => div_nonneg (nc _ mi) pos.le,?_⟩
  intro p
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul]
  by_cases e : (cliqueAt s R p).Nonempty
  · obtain ⟨u,hu,sub⟩ := point_max p e
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ mi _ => nc _ (rows_sub hu mi))).trans
      (upper _ hu)
  · change (∑ i ∈ cliqueAt s R p, c i) ≤ L
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty]
    exact pos.le

/-- The exact LP primitives in the algorithm. The witnesses for these
inequalities are an ordinary feasible primal and dual with equal values.
No integral solutions appear in these conditions. -/
structure Dual (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (price : Atom → ℝ) : Prop where
  nonneg : ∀ u ∈ rows s R, 0 ≤ price u
  cover : ∀ i ∈ s, w i ≤ ∑ u ∈ rows s R with i ∈ u, price u
  primal : ∃ x, MWISR.Feas s R x ∧ ∑ u ∈ rows s R, price u ≤ MWISR.gain s w x

lemma dual_exists (ne : s.Nonempty) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ a, Dual s R w a := by
  obtain ⟨x,xo⟩ := MWISR.PackingLP.exists_optimal s R w
  have gx : 0 ≤ MWISR.gain s w x :=
    sum_nonneg (fun _ mi => mul_nonneg (hw _ mi) (xo.1.1 _ mi))
  suffices hv : ∀ c : MWISR.Values, (∀ i ∈ s, 0 ≤ c i) →
      ∃ u ∈ rows s R, u ⊆ s ∧ MWISR.gain s c w ≤ MWISR.gain s w x * ∑ i ∈ u, c i by
    obtain ⟨a,nn,sum,hits⟩ := MWISR.Cover.of_prices s _ w gx hv
    exact ⟨a,nn,hits,x,xo.1,sum⟩
  intro c nc
  have someRow : (rows s R).Nonempty := (ne.product ne).image _
  obtain ⟨u,hu,best⟩ := exists_max_image _ (fun v => ∑ i ∈ v, c i) someRow
  refine ⟨u,hu,rows_sub hu,?_⟩
  let L := ∑ i ∈ u, c i
  by_cases pos : 0 < L
  · have applied := xo.2 _ (scaling pos nc best)
    have q : MWISR.gain s c w / L = MWISR.gain s w (fun i => c i/L) := by
      unfold MWISR.gain
      rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    exact (div_le_iff₀ pos).mp (q.le.trans applied)
  · have nL : 0 ≤ L := sum_nonneg fun _ hi => nc _ (rows_sub hu hi)
    have cz (i) (hi : i ∈ s) : c i = 0 := by
      let v := cliqueAt s R (pointOf R (i,i))
      have hv : v ∈ rows s R := mem_image.mpr ⟨(i,i),mem_product.mpr ⟨hi,hi⟩,rfl⟩
      have m : i ∈ v := mem_filter.mpr ⟨hi,MWISR.PackingLP.corner _⟩
      exact le_antisymm ((single_le_sum (f := c) (fun _ h => nc _ (rows_sub hv h)) m).trans
        ((best v hv).trans (le_of_not_gt pos))) (nc _ hi)
    have z : MWISR.gain s c w = 0 :=
      sum_eq_zero (fun i hi => by simp [cz _ hi])
    rw [z]
    exact mul_nonneg gx nL

def dualPrices (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) : Atom → ℝ :=
  if e : ∃ a, Dual s R w a then e.choose else fun _ => 0

lemma dualPrices_ok (ne : s.Nonempty) (hw : ∀ i ∈ s, 0 ≤ w i) :
    Dual s R w (dualPrices s R w) := by
  have ex := dual_exists (R := R) ne hw
  rw [dualPrices,dite_eq_left ex]
  exact ex.choose_spec

end GridMW
