module

public import LPGrid.Marks
public import MWISR.Geometry

@[expose] public section

/-!
# Crossing estimates for the tabulated mark

The original crossing estimate names one choice of passing point.
Here we keep that point as a parameter, so the same argument applies
to the finite table. The nearest-witness and local depth estimates
are independent of this choice.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPGrid
open Geo

variable {s u : Family} {R : Rectangles} {m : Mass} {L i j a b c W : ℕ}
  {A : Labels s R m L} {p : Point} {T : MarkTable}

def removal (R : Rectangles) (T : MarkTable) (i : ℕ) := (readMark R T i).1
def mark (R : Rectangles) (T : MarkTable) (i : ℕ) := (readMark R T i).2.2

def Complete (A : Labels s R m L) (T : MarkTable) :=
  ∀ i ∈ s, Correct A i (readMark R T i)

theorem Complete.passing (t : Complete A T) (hi : i ∈ s) (e : removal R T i = W)
    (hw : 1 < W) : A.Pass i W (readMark R T i).2 := by
  subst W
  exact (t i hi).2.2.2 hw

theorem Complete.depth (t : Complete A T) (hW : W ∈ scales L) (z : ℕ) (q : Point) :
    (∑ k ∈ s with removal R T k ≤ W ∧ z ≤ A.label k ∧ A.label k ≤ z+2*W ∧
      (R k).Hit q, m k) ≤ 64*W := by
  apply le_trans _ (A.local_depth hW z q)
  apply Geo.sum_sub
  intro k hk
  obtain ⟨ks,rem,rest⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨ks,(t k ks).1.symm.le.trans rem,rest⟩

/-- The side opposite the mark supplies strict vertical predecessors. -/
private theorem spans (test : A.Pass i W p) (cross : (R i).VCross (R j))
    (out : ¬ (R j).Y.Hit p.2) (e : start W (A.label i) = a) :
    ∃ y, 4*W ≤ (∑ k ∈ A.side W a p y, m k) ∧
      ∀ k ∈ A.side W a p y, (R k).Y.Spans (R j).Y := by
  unfold Labels.Pass at test
  rw [e] at test
  rcases lt_or_ge p.2 (R j).Y.lo with lo | lo
  · refine ⟨(R i).Y.hi,test.2.1,fun k hk => ?_⟩
    obtain ⟨_,_,hit,side⟩ := mem_filter.mp hk
    exact ⟨hit.2.1.trans_lt lo,cross.1.2.trans_le side.2⟩
  have hi : (R j).Y.hi < p.2 := lt_of_not_ge fun h => out ⟨lo,h⟩
  refine ⟨(R i).Y.lo,test.2.2,fun k hk => ?_⟩
  obtain ⟨_,_,hit,side⟩ := mem_filter.mp hk
  exact ⟨side.1.trans_lt cross.1.1,hi.trans_le hit.2.2⟩

private theorem extreme (hj : j ∈ s) (hW : W ∈ scales L) (ha : W ∣ a)
    (close : A.label j < a+2*W) (hb : b ∈ A.crossings j a W)
    (hc : c ∈ A.crossings j a W) (hi : i ∈ A.crossings j a W)
    (lo : A.x b ≤ A.x i) (up : A.x i ≤ A.x c)
    (test : A.Pass i W p) (out : ¬ (R j).Y.Hit p.2) :
    (R i).X.Hit (A.x b) ∨ (R i).X.Hit (A.x c) := by
  by_contra miss
  obtain ⟨is,cross,cell⟩ := mem_filter.mp hi
  have own := (A.spec i is).1
  have left : A.x b ≤ p.1 :=
    (lt_of_not_ge (fun h => miss (.inl ⟨h,lo.trans own.2⟩))).le.trans test.1.1.1
  have right : p.1 ≤ A.x c :=
    test.1.1.2.trans (lt_of_not_ge fun h => miss (.inr ⟨own.1.trans up,h⟩)).le
  obtain ⟨f,hf,g,hg,near⟩ := nearest (A.crossings j a W) A.x p.1
    ⟨b,hb,left⟩ ⟨c,hc,right⟩
  have cost (d) (hd : d ∈ A.crossings j a W) :
      (∑ k ∈ A.through j a W (A.x d), m k) < 2*W := by
    obtain ⟨ds,dc,dl⟩ := mem_filter.mp hd
    exact A.witness_bound ds hj dc hW ha dl close
  have e := cell_unique (start_dvd W (A.label i)) ha (in_start (scale_pos hW) _) cell
  obtain ⟨y,large,all⟩ := spans test cross out e
  have small := Nat.add_lt_add (cost f hf) (cost g hg)
  have bad : 4*W < 2*W+2*W := by
    refine lt_of_le_of_lt (large.trans (sum_cover m ?_)) small
    intro k hk
    have vert := all k hk
    obtain ⟨ks,kl,hp,_⟩ := mem_filter.mp hk
    have hit := A.reaches_witness hb hc left right ks kl hp.1 vert
    rcases near (R k).X hp.1 hit with hx | hx
    · exact .inl (mem_filter.mpr ⟨ks,vert,hx,kl⟩)
    exact .inr (mem_filter.mpr ⟨ks,vert,hx,kl⟩)
  omega

private theorem cell_bound (t : Complete A T) (hW : W ∈ scales L) (hw : 1 < W)
    (hj : j ∈ s) (ha : W ∣ a)
    (sub : ∀ i ∈ u, i ∈ A.crossings j a W ∧ removal R T i = W ∧
      A.label j < A.label i + W ∧ ¬ (R j).Y.Hit (mark R T i)) :
    (∑ i ∈ u, m i) ≤ 128*W := by
  by_cases h : u.Nonempty
  · obtain ⟨k,hk⟩ := h
    obtain ⟨inK,_,gap,_⟩ := sub k hk
    have ne : (A.crossings j a W).Nonempty := ⟨k,inK⟩
    have close : A.label j < a+2*W := by
      have := (mem_filter.mp inK).2.2.2
      omega
    obtain ⟨b,hb,min⟩ := exists_min_image _ A.x ne
    obtain ⟨c,hc,max⟩ := exists_max_image _ A.x ne
    have sum := Nat.add_le_add (t.depth hW a (A.x b,(R j).Y.lo))
      (t.depth hW a (A.x c,(R j).Y.lo))
    refine le_trans (sum_cover m ?_) (sum.trans (by omega))
    intro i hi
    obtain ⟨cross,rem,_,out⟩ := sub i hi
    obtain ⟨is,cr,lo,up⟩ := mem_filter.mp cross
    have hit := extreme hj hW ha close hb hc cross (min i cross) (max i cross)
      (t.passing is rem hw) out
    have vert := hits_of_span cr.1 (hit_lo _)
    have upper : A.label i ≤ a+2*W := by omega
    exact hit.elim (fun hx => .inl (mem_filter.mpr ⟨is,rem.le,lo,upper,hx,vert⟩))
      (fun hx => .inr (mem_filter.mpr ⟨is,rem.le,lo,upper,hx,vert⟩))
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact Nat.zero_le _

theorem Complete.base (t : Complete A T) (hW : W ∈ scales L) (hj : j ∈ s) :
    (∑ i ∈ s with removal R T i = W ∧ (R i).VCross (R j) ∧
      A.label i < A.label j ∧ A.label j < A.label i + W ∧
      ¬ (R j).Y.Hit (mark R T i), m i) ≤ 256*W := by
  have pos := scale_pos hW
  refine le_trans (two_cells (l := A.label) (z := A.label j-W)
    (c := 128*W) pos ?_ ?_) (by omega)
  · intro i hi
    obtain ⟨_,_,_,lo,up,_⟩ := mem_filter.mp hi
    exact ⟨by omega,by omega⟩
  intro a ha
  by_cases hw : 1 < W
  · apply cell_bound t hW hw hj ha
    intro i hi
    obtain ⟨h,cell⟩ := mem_filter.mp hi
    obtain ⟨is,rem,cr,_,gap,out⟩ := mem_filter.mp h
    exact ⟨mem_filter.mpr ⟨is,cr,cell⟩,rem,gap,out⟩
  apply le_trans _ (Nat.zero_le _)
  apply le_of_eq
  apply sum_eq_zero
  intro i hi
  obtain ⟨_,_,_,lo,up,_⟩ := mem_filter.mp (mem_filter.mp hi).1
  omega

end MWISR.LPGrid
