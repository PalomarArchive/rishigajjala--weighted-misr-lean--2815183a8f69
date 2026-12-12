module

public import Bands.BigPieces

@[expose] public section

/-! The large-box step uses one common pair of probe medians and a single
horizontal support box. Even when the box is empty of surviving labels,
its profile is certified by the original family before the vertical cuts. -/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace Big

variable {A : Board} {B : Trial} {F U : IDSet} {j r : ℕ} {Q : Box}
  {x y a b : ℝ}

def horizontal (A : Board) (Q : Box) (U : IDSet) (y : ℝ) (M : Box) : HSupport :=
  ⟨M,{y},U,A.gridX.filter M.X.hit,A.cloud.mass Q / A.scale.Γ⟩

def supports (A : Board) (Q : Box) (U : IDSet) (a b y : ℝ) :=
  (sliver Q.Y a b).image (horizontal A Q U y)

def dropped (A : Board) (U : IDSet) (a b : ℝ) :=
  U.filter fun i => ∃ z ∈ ({a,b} : Finset ℝ), (A.rect i).X.hit z

lemma loss (h : A.Valid) (pack : A.Packing U Q)
    (br : Bracket A.gridX Q A.rect A.w U A.scale.L x a b) :
    A.W (dropped A U a b) ≤ (2 / A.scale.L) * A.W U := by
  refine line_cost (rect := A.rect) (cuts := {a,b}) h.scales.lp (h.nn pack.sub)
    ((card_insert_le a {b}).trans (by simp)) ?_ (filter_subset _ _) ?_
  · intro z hz
    rcases mem_insert.mp hz with rfl|hb
    · exact br.lowL
    · obtain rfl := mem_singleton.mp hb
      exact br.lowR
  · exact fun i hi => (mem_filter.mp hi).2

lemma certified (h : A.Valid) (p : A.Packing F A.outer) (c : Call A B F j r Q U)
    (br : Bracket A.gridX Q A.rect A.w U A.scale.L x a b) :
    ∀ S ∈ supports A Q U a b y, Profile A.scale.L F A.rect A.w S ∧ S.box.within Q := by
  intro S hs
  obtain ⟨M,hm,rfl⟩ := mem_image.mp hs
  obtain ⟨l,u,e⟩ := mem_sliver.mp hm
  have nn : 0 ≤ A.cloud.mass Q / A.scale.Γ := div_nonneg (A.valid_mass h _) h.scales.gp.le
  refine ⟨⟨nn,?_,c.labels,?_,?_,?_⟩,br.between.pieces.sub M (mem_union_right _ hm)⟩
  · simp only [horizontal,card_singleton,Nat.cast_one]
    exact (by norm_num : (1:ℝ) ≤ 2).trans h.scales.ltwo
  · intro i hi
    change Overlap (A.rect i).Y M.Y
    rw [e]
    exact overlap_of_within (c.fit i hi).2
  · intro z hz
    change z ∈ A.gridX.filter M.X.hit at hz
    obtain ⟨g,hz⟩ := mem_filter.mp hz
    unfold Span.hit at hz
    rw [l,u] at hz
    exact lt_of_not_ge (br.high z g hz.1 hz.2)
  · intro g hg clear
    have empty : (F.filter fun i => (A.rect i).within M ∧ (A.rect i).X.within g) = ∅ := by
      refine filter_eq_empty_iff.mpr ?_
      intro i hi hit
      obtain ⟨z,gz,rz⟩ := (h.probes (p.sub hi)).1
      have inside := shup hit.2 rz
      exact clear z (mem_filter.mpr ⟨gz,shup hg inside⟩) inside
    change (∑ i ∈ F with (A.rect i).within M ∧ (A.rect i).X.within g, A.w i) ≤
      A.cloud.mass Q / A.scale.Γ
    rw [empty,sum_empty]
    exact nn

lemma num (A : Board) (Q : Box) (U : IDSet) (a b y : ℝ) :
    (supports A Q U a b y).card ≤ 1 := card_image_le.trans (sliver_card _ _ _)

lemma price (h : A.Valid) (Q : Box) (U : IDSet) (a b y : ℝ) :
    (∑ S ∈ supports A Q U a b y, S.cap) ≤ A.cloud.mass Q / A.scale.Γ := by
  have cnt : ((supports A Q U a b y).card : ℝ) ≤ 1 := by exact_mod_cast num A Q U a b y
  have nn := div_nonneg (A.valid_mass h Q) h.scales.gp.le
  refine le_trans (sum_by_card (u := A.cloud.mass Q / A.scale.Γ) ?_ nn cnt)
    (one_mul _).le
  intro S hS
  obtain ⟨M,_,rfl⟩ := mem_image.mp hS
  exact le_rfl

lemma covered (h : A.Valid) (g : B.Valid A) (p : A.Packing F A.outer)
    (c : Call A B F j r Q U) (big : ¬Small A B j Q) (a b : ℝ) (hy : Q.Y.hit y) :
    ∀ i ∈ U, (∃ P ∈ kids Q a b y hy, (A.rect i).within P) ∨
      i ∈ dropped A U a b ∨ Mark (supports A Q U a b y) (A.rect i) (A.w i) := by
  intro i hi
  by_cases drop : i ∈ dropped A U a b
  · exact .inr (.inl drop)
  have na : ¬ (A.rect i).X.hit a :=
    fun h => drop (mem_filter.mpr ⟨hi,a,mem_insert_self _ _,h⟩)
  have nb : ¬ (A.rect i).X.hit b :=
    fun h => drop (mem_filter.mpr ⟨hi,b,mem_insert_of_mem (mem_singleton_self _),h⟩)
  rcases route (hy := hy) (c.fit i hi) na nb with out|⟨M,hm,fit,cut⟩
  · exact .inl out
  · refine .inr (.inr ⟨horizontal A Q U y M,mem_image_of_mem _ hm,
      ⟨fit,y,mem_singleton_self _,cut⟩,?_⟩)
    apply (g.current_le h (p.sub (c.labels hi)) (c.pending i hi)).trans
    apply (le_div_iff₀ h.scales.gp).mpr
    rw [mul_comm]
    exact (lt_of_not_ge big).le

end Big

theorem bigTheorem : BigTheorem := by
  intro A B F j r Q U h g p c ne big
  have pack := c.packing p
  have pick (i : ℕ) : ∃ m : ℝ × ℝ, i ∈ U →
      m.1 ∈ A.gridX ∧ m.2 ∈ A.gridY ∧ (A.rect i).hit m.1 m.2 := by
    by_cases hi : i ∈ U
    · obtain ⟨⟨x,hx,sx⟩,y,hy,sy⟩ := h.probes (pack.sub hi)
      exact ⟨(x,y),fun _ => ⟨hx,hy,sx,sy⟩⟩
    · exact ⟨(0,0),fun e => (hi e).elim⟩
  let f (i : ℕ) := (Classical.choose (pick i)).1
  let u (i : ℕ) := (Classical.choose (pick i)).2
  have ok (i) (hi : i ∈ U) :
      f i ∈ A.gridX ∧ u i ∈ A.gridY ∧ (A.rect i).hit (f i) (u i) :=
    Classical.choose_spec (pick i) hi
  have nu : U.Nonempty := ne.mono (filter_subset _ _)
  obtain ⟨x,mx⟩ := median U f nu
  obtain ⟨y,my⟩ := median U u nu
  obtain ⟨i,hi,ex⟩ := mx.chosen
  obtain ⟨k,hk,ey⟩ := my.chosen
  have px : Q.X.hit x := ex ▸ shup (c.fit _ hi).1 (ok i hi).2.2.1
  have py : Q.Y.hit y := ey ▸ shup (c.fit _ hk).2 (ok k hk).2.2.2
  obtain ⟨a,b,br⟩ := bracket A.gridX Q A.rect A.w U A.scale.L x px c.fit (h.nn pack.sub)
  have ga : a ∈ A.gridX := br.left.elim (fun e => e.symm ▸ c.grid.1.1) id
  have gb : b ∈ A.gridX := br.right.elim (fun e => e.symm ▸ c.grid.1.2) id
  have gy : y ∈ A.gridY := ey ▸ (ok k hk).2.1
  exact ⟨⟨Big.kids Q a b y py,Big.dropped A U a b,Big.supports A Q U a b y⟩,
    Big.disjoint_kids br.between py,Big.four Q a b y py,
    fun _ hp => Big.on_grid c.grid ga gb gy hp,
    fun _ hp => Big.halves mx my (fun i hi => (ok i hi).2.2) br hp,
    filter_subset _ _,Big.loss h pack br,Big.certified h p c br,
    Big.num _ _ _ _ _ _,Big.price h Q U a b y,Big.covered h g p c big a b py⟩

end GridMW
