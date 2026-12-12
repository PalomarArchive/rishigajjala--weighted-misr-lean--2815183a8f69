module

public import Global.Basic
public import Global.Large
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}
variable {a : Scale}

lemma Scale.Valid.dreal (h : a.Valid i) : (262144 : ℝ) ≤ a.D := by exact_mod_cast h.large
lemma Scale.Valid.dpos (h : a.Valid i) : 0 < (a.D : ℝ) := by linarith [h.dreal]
lemma Scale.Valid.lge (h : a.Valid i) : (a.D : ℝ) ≤ a.L := by
  exact le_self_pow₀ (by linarith [h.dreal] : (1:ℝ) ≤ a.D) (by decide : 4 ≠ 0)
lemma Scale.Valid.ltwo (h : a.Valid i) : 2 ≤ a.L := by linarith [h.lge,h.dreal]
lemma Scale.Valid.lp (h : a.Valid i) : 0 < a.L := h.dpos.trans_le h.lge
lemma Scale.Valid.Γtwo (h : a.Valid i) : 2 ≤ a.Γ :=
  h.ltwo.trans (le_self_pow₀ (by linarith [h.ltwo] : 1 ≤ a.L) (by decide : 8 ≠ 0))
lemma Scale.Valid.gp (h : a.Valid i) : 0 < a.Γ := by linarith [h.Γtwo]
lemma Scale.Valid.keep (h : a.Valid i) : 0 ≤ 1-2*a.α := by linarith [h.small]

lemma Trial.Valid.cap_pos (b : B.Valid A) (h : A.Valid) (j : ℕ) :
    0 < B.cap A.scale j := div_pos (b.positive _) h.scales.gp

lemma Trial.Valid.cap_lt (b : B.Valid A) (h : A.Valid) (j : ℕ) :
    B.cap A.scale j < B.lower j :=
  (div_lt_self (b.positive _) (by linarith [h.scales.Γtwo]))

lemma Trial.Valid.current_le (b : B.Valid A) (h : A.Valid)
    (hi : i ∈ A.labels) (hj : B.left j i) : A.w i ≤ B.upper j := by
  rcases hj.2.eq_or_lt with e | lt
  · rw [← e]
    exact (b.interval _ hi hj.1).2
  · exact (b.light j _ hi hj.1 lt).trans ((b.cap_lt h j).le.trans (b.ordered j))

lemma Trial.Valid.budget (b : B.Valid A) (h : A.Valid) (sub : U ⊆ A.labels) (pj : 0 < j) :
    (↑(B.current j U).card : ℝ) * A.scale.L * B.cap A.scale j ≤
      (A.scale.L / A.scale.Γ) * A.W (B.current j U) := by
  have le : (↑(B.current j U).card : ℝ) * B.lower j ≤ A.W (B.current j U) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨m,e⟩ := mem_filter.mp hi
    exact e ▸ (b.interval _ (sub m) (e.symm ▸ pj)).1
  rw [Trial.cap]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left le
    (div_nonneg h.scales.lp.le h.scales.gp.le))
  ring

lemma Coarse.Valid.heavy (z : Z.Valid A B j Q) (h : A.Valid) (b : B.Valid A)
    (pj : 0 < j) (m : Coarse.ordinary A B j Q i) :
    Stab Z.ax (A.rect i).X ∧ Stab Z.ay (A.rect i).Y := by
  obtain ⟨hi,hj,f⟩ := m
  have cost : B.lower j ≤ A.w i := hj ▸ (b.interval _ hi (hj.symm ▸ pj)).1
  have big := ((b.cap_lt h j).trans_le cost).trans_le (h.cover i hi)
  constructor
  · by_contra missing
    exact big.not_ge ((h.mass_mono (P := A.rect i) (Q := ⟨(A.rect i).X,Q.Y⟩)
      ⟨srefl _,f.2⟩).trans (z.gapX _ f.1 missing))
  · by_contra missing
    exact big.not_ge ((h.mass_mono (P := A.rect i) (Q := ⟨Q.X,(A.rect i).Y⟩)
      ⟨f.1,srefl _⟩).trans (z.gapY _ f.2 missing))

lemma Coarse.Valid.usable (z : Z.Valid A B j Q) (h : A.Valid) (b : B.Valid A)
    (p : A.Packing F A.outer) (c : Call A B F j r Q U) (pj : 0 < j)
    (ne : (B.current j U).Nonempty) : Bands.Valid (Z.problem A B j Q U) := by
  have pu := c.packing p
  have sub : B.current j U ∪ B.later j U ⊆ U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have sz : (B.current j U).card ≤ A.labels.card :=
    card_le_card ((filter_subset _ _).trans pu.sub)
  refine ⟨h.scales.large,(Nat.mul_le_mul_left 4 sz).trans_lt h.scales.room,ne,?_,
    fun i hi => h.weights _ (pu.sub (sub hi)),
    fun _ hi _ ht => pu.disjoint _ (sub hi) _ (sub ht),fun _ hi => pu.fit _ (sub hi),
    fun _ hi => (h.input _ (pu.sub (mem_filter.mp hi).1)).2.1,z.localX,z.localY,z.walls,
    z.tree,?_,(b.cap_pos h j).le,?_,?_,?_⟩
  · exact disjoint_left.mpr fun i a e => (mem_filter.mp e).2 (mem_filter.mp a).2
  · intro i hi
    obtain ⟨m,t⟩ := mem_filter.mp hi
    exact z.heavy h b pj ⟨pu.sub m,t,pu.fit _ m⟩
  · intro i hi
    obtain ⟨m,t⟩ := mem_filter.mp hi
    exact b.light j i (pu.sub m) (c.pending i m).1 (lt_of_le_of_ne (c.pending i m).2 t)
  · intro I inside gap
    let R := (B.later j U).filter (fun i => (A.rect i).X.within I)
    have pack : A.Packing R ⟨I,Q.Y⟩ := pu.restrict
      ((filter_subset _ _).trans (filter_subset _ _)) (fun i hi =>
      ⟨(mem_filter.mp hi).2,(pu.fit _ (mem_filter.mp (mem_filter.mp hi).1).1).2⟩)
    exact (pack.price h).trans (z.gapX _ inside gap)
  · intro I inside gap
    let R := (B.later j U).filter (fun i => (A.rect i).Y.within I)
    have pack : A.Packing R ⟨Q.X,I⟩ := pu.restrict
      ((filter_subset _ _).trans (filter_subset _ _)) (fun i hi =>
      ⟨(pu.fit _ (mem_filter.mp (mem_filter.mp hi).1).1).1,(mem_filter.mp hi).2⟩)
    exact (pack.price h).trans (z.gapY _ inside gap)

lemma Coarse.Valid.profile (z : Z.Valid A B j Q) (h : A.Valid) (b : B.Valid A)
    (p : A.Packing F A.outer) (c : Call A B F j r Q U)
    {q : HSupport} (e : Costly (Z.problem A B j Q U) q) :
    Profile A.scale.L F A.rect A.w q := by
  have eq : q.cap = B.cap A.scale j := e.cap
  have sub : B.current j U ∪ B.later j U ⊆ U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  refine ⟨eq.symm ▸ (b.cap_pos h j).le,?_,e.sub.trans (sub.trans c.labels),
    e.meets,e.costly,?_⟩
  · have cnt : q.lines.card ≤ A.scale.D := e.count
    exact (Nat.cast_le.mpr cnt).trans h.scales.lge
  · intro I hi avoid
    have fit : q.box.within Q := e.fit
    have gap : ¬Stab Z.ax I := by
      rintro ⟨x,hx,hix⟩
      exact avoid x (e.anchors.symm ▸ mem_filter.mpr ⟨hx,shup hi hix⟩) hix
    let U' := F.filter fun i => (A.rect i).within q.box ∧ (A.rect i).X.within I
    have pp : A.Packing U' ⟨I,Q.Y⟩ :=
      p.restrict (filter_subset _ _) (fun _ hm =>
        ⟨(mem_filter.mp hm).2.2,strans (mem_filter.mp hm).2.1.2 fit.2⟩)
    rw [eq]
    exact (pp.price h).trans (z.gapX _ (strans hi fit.1) gap)

end GridMW
