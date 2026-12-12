module

public import AxisParallelGuillotineCuts.Analysis.Counting
public import AxisParallelGuillotineCuts.Analysis.Separator
public import AxisParallelGuillotineCuts.Analysis.Shells
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine.Staircase

open Finset Counting
open scoped BigOperators
noncomputable section
open Classical

/-- Any one of the thin blue rectangles representing band `i`. -/
def Blue (N i : ℕ) (r : Box) : Prop :=
  (i : ℝ) - 1/10 < r.left ∧ r.right < (i : ℝ) + 1/10 ∧
  r.bot = bottom i ∧ r.top = top N i

structure Window where
  left : ℝ
  right : ℝ
  bot : ℝ
  top : ℝ

def rail (N i : ℕ) : Bool → Window
  | true => ⟨axis i, 3*(N : ℝ), top N i-3/5, top N i-2/5⟩
  | false => ⟨-2*(N : ℝ), axis i, bottom i-3/5, bottom i-2/5⟩

def Hosted (w : Window) (r : Box) : Prop :=
  w.left ≤ r.left ∧ r.right ≤ w.right ∧ w.bot ≤ r.bot ∧ r.top ≤ w.top

def distance (side : Bool) (i : ℕ) (x : ℝ) : ℝ :=
  match side with
  | true => x - axis i
  | false => axis i - x

/-- The full open vertical segment from `lo` to `hi` avoids the interiors
of all selected rectangles. The weak horizontal inequalities allow tangency. -/
def Clear (S : Family ℝ) (x lo hi : ℝ) : Prop :=
  ∀ q, S q → q.bot < hi → lo < q.top → q.right ≤ x ∨ x ≤ q.left

/-- The vertical separator between two selected blue rectangles is clear all
the way from the right mark's bottom to the left mark's top. This strengthens
`forced_separator` from rectangles contained in the span to every rectangle
whose interior overlaps it. The induction selects a vertical node of the tree. -/
theorem full_separator {S : Family ℝ} (tree : Slicable S) (A B : Box)
    (ha : S A) (hb : S B) (haz : MeetsHeight A 0) (hbz : MeetsHeight B 0)
    (ord : A.right ≤ B.left) :
    ∃ x, A.right ≤ x ∧ x ≤ B.left ∧ Clear S x B.bot A.top := by
  induction tree with
  | leaf S one =>
    have eq := one A B ha hb
    subst B
    exact (not_le_of_gt A.width_pos ord).elim
  | @vert L R c lo hi left right ihl ihr =>
    rcases ha with al | ar <;> rcases hb with bl | br
    · obtain ⟨x,ax,xb,ok⟩ := ihl al bl
      refine ⟨x,ax,xb,?_⟩
      intro q hq qb qt
      rcases hq with ql | qr
      · exact ok q ql qb qt
      · exact Or.inr (xb.trans (B.width_pos.le.trans ((lo B bl).trans (hi q qr))))
    · refine ⟨c, lo A al, hi B br, ?_⟩
      intro q hq _ _
      exact hq.elim (fun h => Or.inl (lo q h)) (fun h => Or.inr (hi q h))
    · exact (not_le_of_gt A.width_pos (ord.trans
        (B.width_pos.le.trans ((lo B bl).trans (hi A ar))))).elim
    · obtain ⟨x,ax,xb,ok⟩ := ihr ar br
      refine ⟨x,ax,xb,?_⟩
      intro q hq qb qt
      rcases hq with ql | qr
      · exact Or.inl ((lo q ql).trans ((hi A ar).trans (A.width_pos.le.trans ax)))
      · exact ok q qr qb qt
  | @horiz L R y lo hi lower upper ihl ihr =>
    rcases ha with al | ar <;> rcases hb with bl | br
    · obtain ⟨x,ax,xb,ok⟩ := ihl al bl
      refine ⟨x,ax,xb,?_⟩
      intro q hq qb qt
      rcases hq with ql | qr
      · exact ok q ql qb qt
      · exact (not_lt_of_ge ((lo A al).trans (hi q qr)) qb).elim
    · exact (not_lt_of_ge ((lo A al).trans ((hi B br).trans hbz.1.le)) haz.2).elim
    · exact (not_lt_of_ge ((lo B bl).trans ((hi A ar).trans haz.1.le)) hbz.2).elim
    · obtain ⟨x,ax,xb,ok⟩ := ihr ar br
      refine ⟨x,ax,xb,?_⟩
      intro q hq qb qt
      rcases hq with ql | qr
      · exact (not_lt_of_ge ((lo q ql).trans (hi B br)) qt).elim
      · exact ok q qr qb qt

/-- A real coordinate in the actual open distance shell and inside the rail,
with the entire rail height clear for the fixed selected family. -/
def Hit (S : Family ℝ) (N C T i : ℕ) (side : Bool) : Prop :=
  let w := rail N i side
  ∃ x : ℝ, w.left < x ∧ x < w.right ∧ (T : ℝ) < distance side i x ∧
    distance side i x < 3*((C*T : ℕ) : ℝ)/4 ∧ Clear S x w.bot w.top

def hitBands (S : Family ℝ) (N C T : ℕ) (side : Bool) : Finset ℕ :=
  (range N).filter (fun i => Hit S N C T i side)

theorem hit_avoids_hosted {S : Family ℝ} {N C T i : ℕ} {side : Bool}
    (hit : Hit S N C T i side) :
    ∃ x : ℝ, (T : ℝ) < distance side i x ∧ distance side i x < 3*((C*T : ℕ) : ℝ)/4 ∧
      ∀ q, S q → Hosted (rail N i side) q → q.right ≤ x ∨ x ≤ q.left := by
  obtain ⟨x,_,_,lo,hi,ok⟩ := hit
  refine ⟨x,lo,hi,?_⟩
  intro q hq hh
  exact ok q hq (q.height_pos.trans_le hh.2.2.2) (hh.2.2.1.trans_lt q.height_pos)

private theorem restrict_clear {S : Family ℝ} {x a b c d : ℝ}
    (clear : Clear S x a d) (ab : a ≤ b) (cd : c ≤ d) : Clear S x b c := by
  intro q hq qbot qtop
  exact clear q hq (qbot.trans_le cd) (ab.trans_lt qtop)

private theorem half_width {C T : ℕ} (hC : 2 ≤ C) (hT : 0 < T) :
    ((C/2*T : ℕ) : ℝ) < 3*((C*T : ℕ) : ℝ)/4 := by
  have h : 2*(C/2) ≤ C := by omega
  have h' : 2*(C/2*T) ≤ C*T := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right T h
  have hR : 2*((C/2*T : ℕ) : ℝ) ≤ ((C*T : ℕ) : ℝ) := by exact_mod_cast h'
  have hp : 0 < ((C*T : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0<C) hT
  linarith

/-- A nontrivial block of selected blue bands supplies the concrete, signed
shell certificates required by the numerical counting lemma. -/
theorem markSplit_of_slicable {S : Family ℝ} (tree : Slicable S)
    (N C T h : ℕ) (hC : 2 ≤ C) (hT : 0 < T) (marked : Finset ℕ)
    (inside : marked ⊆ range N) (blue : ∀ i ∈ marked, ∃ q, S q ∧ Blue N i q) :
    MarkSplit marked (hitBands S N C T true) (hitBands S N C T false)
      (C/2*T) h T := by
  classical
  intro hn htwo
  let A := marked ∩ block (C/2*T) h
  let u := A.min' hn
  let v := A.max' hn
  have hu : u ∈ A := A.min'_mem hn
  have hv : v ∈ A := A.max'_mem hn
  have huv : u < v := by
    by_contra! hnlt
    have sub : A ⊆ {u} := by
      intro i hi
      have h₁ : u ≤ i := A.min'_le _ hi
      have h₂ : i ≤ v := A.le_max' _ hi
      exact mem_singleton.mpr (by omega)
    have hc := card_le_card sub
    rw [card_singleton] at hc
    change 2 ≤ A.card at htwo
    omega
  have huM := (mem_inter.mp hu).1
  have hvM := (mem_inter.mp hv).1
  have hvN := mem_range.mp (inside hvM)
  obtain ⟨p,hp,pl,pr,pb,pt⟩ := blue u huM
  obtain ⟨q,hq,ql,qr,qb,qt⟩ := blue v hvM
  have hUV : (u : ℝ)+1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt huv
  have hVN : (v : ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hvN
  have hzP : MeetsHeight p 0 := by
    constructor <;> simp only [pb,pt,bottom,top] <;> linarith [Nat.cast_nonneg (α := ℝ) u]
  have hzQ : MeetsHeight q 0 := by
    constructor <;> simp only [qb,qt,bottom,top] <;> linarith [Nat.cast_nonneg (α := ℝ) v]
  obtain ⟨x,px,xq,ok⟩ := full_separator tree p q hp hq hzP hzQ (by linarith)
  have hxL : (u : ℝ)-1/10 < x := pl.trans (p.width_pos.trans_le px)
  have hxR : x < (v : ℝ)+1/10 := (xq.trans_lt q.width_pos).trans qr
  refine ⟨x,hxL,hxR,?_⟩
  intro i hi
  obtain ⟨hui,hiv⟩ := mem_Ico.mp hi
  have iLo : (u : ℝ) ≤ i := by exact_mod_cast hui
  have iHi : (i : ℝ)+1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt hiv
  have insideI : i ∈ range N := mem_range.mpr (lt_trans hiv hvN)
  have posI : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have posU : (0:ℝ) ≤ u := Nat.cast_nonneg u
  have shell := half_width hC hT
  have loU : q.bot ≤ (rail N i true).bot := by
    simp only [qb,rail,bottom,top]; linarith
  have hiU : (rail N i true).top ≤ p.top := by
    simp only [pt,rail,top]; linarith
  have loL : q.bot ≤ (rail N i false).bot := by
    simp only [qb,rail,bottom]; linarith
  have hiL : (rail N i false).top ≤ p.top := by
    simp only [pt,rail,top,bottom]; linarith
  constructor
  · intro near far
    apply mem_filter.mpr
    refine ⟨insideI,x,?_,?_,near,far.trans shell,restrict_clear ok loU hiU⟩
    · change (i : ℝ)+1/2 < x
      change (T : ℝ) < x-((i : ℝ)+1/2) at near
      linarith [Nat.cast_nonneg (α := ℝ) T]
    · change x < 3*(N : ℝ)
      linarith
  · intro near far
    apply mem_filter.mpr
    refine ⟨insideI,x,?_,?_,near,far.trans shell,restrict_clear ok loL hiL⟩
    · change -2*(N : ℝ) < x
      linarith
    · change x < (i : ℝ)+1/2
      change (T : ℝ) < (i : ℝ)+1/2-x at near
      linarith [Nat.cast_nonneg (α := ℝ) T]

/-- No cut certificates are hypotheses: for a slicable selected family, mark
any bands represented by blue rectangles and count its actual full-height
shell clearances, separately for the upper and lower boxes. -/
theorem forced_hits_of_slicable {S : Family ℝ} (tree : Slicable S)
    (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C) (marked : Finset ℕ)
    (inside : marked ⊆ range (C^k))
    (blue : ∀ i ∈ marked, ∃ q, S q ∧ Blue (C^k) i q) :
    k * marked.card ≤
      (∑ j ∈ range k, ((hitBands S (C^k) C (C^j) true).card +
                        (hitBands S (C^k) C (C^j) false).card)) + k*(8*C^(k-1)) := by
  have fits (j : ℕ) (d : Bool) : hitBands S (C^k) C (C^j) d ⊆ range (C^k) :=
    filter_subset _ _
  have h := forced_hits C k evenC hC marked
    (fun j => hitBands S (C^k) C (C^j) true)
    (fun j => hitBands S (C^k) C (C^j) false) inside
    (fun j _ h _ => markSplit_of_slicable tree _ C _ h hC (pow_pos (by omega) _) marked inside blue)
  simpa only [inter_eq_left.mpr (fits _ _)] using h


/-- Exactly the occupied blue bands of the given selection. -/
def represented (S : Family ℝ) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun i => ∃ q, S q ∧ Blue N i q)

/-- The density bound directly on the selected rectangles, with all marked
bands, hit identities and real cut witnesses determined from that selection. -/
theorem selected_density {S : Family ℝ} (tree : Slicable S)
    (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C) :
    k * (represented S (C^k)).card ≤
      (∑ j ∈ range k, ((hitBands S (C^k) C (C^j) true).card +
                        (hitBands S (C^k) C (C^j) false).card)) + k*(8*C^(k-1)) :=
  forced_hits_of_slicable tree C k evenC hC _ (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2)

/-- Choose all the abscissas in one physical rail simultaneously. Each one
lies in its required open shell and avoids every selected hosted rectangle. -/
theorem common_rail_abscissas (S : Family ℝ) (N C i : ℕ) (d : Bool) :
    ∃ x : ℕ → ℝ, ∀ j, i ∈ hitBands S N C (C^j) d →
      ((C^j : ℕ) : ℝ) < distance d i (x j) ∧
      distance d i (x j) < 3*((C*(C^j) : ℕ) : ℝ)/4 ∧
      ∀ q, S q → Hosted (rail N i d) q → q.right ≤ x j ∨ x j ≤ q.left := by
  classical
  have one (j : ℕ) : ∃ x : ℝ, i ∈ hitBands S N C (C^j) d →
      ((C^j : ℕ) : ℝ) < distance d i x ∧
      distance d i x < 3*((C*(C^j) : ℕ) : ℝ)/4 ∧
      ∀ q, S q → Hosted (rail N i d) q → q.right ≤ x ∨ x ≤ q.left := by
    by_cases hi : i ∈ hitBands S N C (C^j) d
    · obtain ⟨x,ok⟩ := hit_avoids_hosted (mem_filter.mp hi).2
      exact ⟨x,fun _ => ok⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  exact ⟨fun j => (one j).choose, fun j => (one j).choose_spec⟩

/-- Using the placed copy's strict interior bounds suffices to apply a hit to
every selected member. `true` indexes an upper host and `false` a lower one. -/
theorem host_hit_abscissas (S : Family ℝ) (N C : ℕ) (i : Fin N) (d : Bool) :
    ∃ x : ℕ → ℝ, ∀ j, i.val ∈ hitBands S N C (C^j) d →
      ((C^j : ℕ) : ℝ) < distance d i (x j) ∧
      distance d i (x j) < 3*((C*(C^j) : ℕ) : ℝ)/4 ∧
      ∀ q, S q → (host d i).bot < q.bot → q.top < (host d i).top →
        q.right ≤ x j ∨ x j ≤ q.left := by
  have one (j : ℕ) : ∃ x : ℝ, i.val ∈ hitBands S N C (C^j) d →
      ((C^j : ℕ) : ℝ) < distance d i x ∧ distance d i x < 3*((C*(C^j) : ℕ) : ℝ)/4 ∧
      ∀ q, S q → (host d i).bot < q.bot → q.top < (host d i).top →
        q.right ≤ x ∨ x ≤ q.left := by
    by_cases h : i.val ∈ hitBands S N C (C^j) d
    · have hit : Hit S N C (C^j) i d := (mem_filter.mp h).2
      obtain ⟨x,_,_,lo,hi,ok⟩ := hit
      refine ⟨x,fun _ => ⟨lo,hi,?_⟩⟩
      intro q hq botHint topHint
      apply ok q hq
      · cases d <;> exact q.height_pos.trans topHint
      · cases d <;> exact botHint.trans q.height_pos
    · exact ⟨0,fun o => (h o).elim⟩
  exact ⟨fun j => (one j).choose, fun j => (one j).choose_spec⟩

/-- The indices of the actual blue rectangles in the selection. -/
def activeBands (S : Family ℝ) (N k : ℕ) : Finset (Fin N) :=
  univ.filter (fun i => ∃ j : Fin k, S (blue N k i j))

/-- Count only the occupied bands in the explicit staircase construction. -/
theorem actual_blue_density {S : Family ℝ} (tree : Slicable S)
    (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C) :
    k * (activeBands S (C^k) k).card ≤
      (∑ j ∈ range k, ((hitBands S (C^k) C (C^j) true).card +
                        (hitBands S (C^k) C (C^j) false).card)) + k*(8*C^(k-1)) := by
  let A := activeBands S (C^k) k
  have sub : A.image Fin.val ⊆ range (C^k) := by
    intro i hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr l.isLt
  have hblue (i : ℕ) (hi : i ∈ A.image Fin.val) : ∃ q, S q ∧ Blue (C^k) i q := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hl).2
    exact ⟨blue (C^k) k l j,hj,(blue_bounds l j).1,(blue_bounds l j).2,rfl,rfl⟩
  have hd := forced_hits_of_slicable tree C k evenC hC _ sub hblue
  simpa only [card_image_of_injective _ Fin.val_injective] using hd


/-- The price labels hit in one physical host, in the index type used by
`PlacedCopy.loss`. -/
def hitLevels (S : Family ℝ) (N C k : ℕ) (d : Bool) (i : Fin N) : Finset (Fin k) :=
  univ.filter (fun j => i.val ∈ hitBands S N C (C^j.val) d)

/-- Counting first by labels and first by hosts give the same number of hits. -/
theorem hit_total_by_host (S : Family ℝ) (N C k : ℕ) (d : Bool) :
    (∑ j ∈ range k, (hitBands S N C (C^j) d).card) =
    ∑ i : Fin N, (hitLevels S N C k d i).card := by
  classical
  let val (j i : ℕ) : ℕ := if i ∈ hitBands S N C (C^j) d then 1 else 0
  have col (j : ℕ) : (hitBands S N C (C^j) d).card = ∑ i : Fin N, val j i := by
    rw [Fin.sum_univ_eq_sum_range]
    exact card_eq_sum_ite (filter_subset _ _)
  have row (i : Fin N) : (hitLevels S N C k d i).card = ∑ j : Fin k, val j i := by
    simpa only [hitLevels, val, Nat.cast_id] using
      (sum_boole (R := ℕ) (fun (j : Fin k) => i.val ∈ hitBands S N C (C^j.val) d) univ).symm
  calc
    _ = ∑ j : Fin k, ∑ i : Fin N, val j i := by rw [← Fin.sum_univ_eq_sum_range]; simp_rw [col]
    _ = ∑ i : Fin N, ∑ j : Fin k, val j i := sum_comm
    _ = _ := by simp_rw [← row]

/-- The forced deficits indexed directly by physical host, ready for adding
the local placed-copy bounds. -/
theorem actual_blue_density_by_host {S : Family ℝ} (tree : Slicable S)
    (C k : ℕ) (evenC : Even C) (hC : 2 ≤ C) :
    k * (activeBands S (C^k) k).card ≤
      (∑ i : Fin (C^k), ((hitLevels S (C^k) C k true i).card +
                           (hitLevels S (C^k) C k false i).card)) + k*(8*C^(k-1)) := by
  have h := actual_blue_density tree C k evenC hC
  rw [sum_add_distrib, hit_total_by_host, hit_total_by_host, ← sum_add_distrib] at h
  exact h


/-- Every paid price in the host's index set has its own allowed crossing
coordinate in the construction's exact `PriceInterval`. This is the direct
input lemma for `PlacedCopy.loss` when applied to the selected local copy. -/
theorem hit_price_witness {S : Family ℝ} {N C k : ℕ} (hC : 16 ≤ C)
    (i : Fin N) (d : Bool) (j : Fin k) (hj : j ∈ hitLevels S N C k d i) :
    ∃ x : ℝ, (interval C hC d i j).Hit x ∧
      ∀ q, S q → (host d i).bot < q.bot → q.top < (host d i).top →
        q.right ≤ x ∨ x ≤ q.left := by
  obtain ⟨x,ok⟩ := host_hit_abscissas S N C i d
  obtain ⟨lo,hi,avoid⟩ := ok j (mem_filter.mp hj).2
  have hf : 3*((C*(C^j.val) : ℕ) : ℝ)/4 = far C j := by
    simp only [far,near,Nat.cast_mul]; ring
  rw [hf] at hi
  change near C j < distance d i (x j) at lo
  refine ⟨x j,?_,avoid⟩
  cases d <;>
    simp only [interval,Bool.false_eq_true,ite_false,ite_true,PriceInterval.Hit,distance] at * <;>
    constructor <;> linarith

end
end AxisParallelGuillotineCuts.Guillotine.Staircase
