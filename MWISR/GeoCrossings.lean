module

public import MWISR.GeoRemoval

@[expose] public section

/-!
Two nearest witnesses control the vertical predecessors selected by a side
test. Two extremal witnesses then suffice to count removed proper crossings.
-/
noncomputable section
open Classical Finset
namespace MWISR.Geo

variable {s u : Family} {R : Rectangles} {m : Mass} {L : ℕ}

/-- Every segment containing z that hits a member of the finite sequence x|E
also hits one of its two closest members on either side of z. -/
theorem nearest (E : Family) (x : ℕ → ℝ) (z : ℝ)
    (hl : ∃ b ∈ E, x b ≤ z) (hr : ∃ c ∈ E, z ≤ x c) :
    ∃ b ∈ E, ∃ c ∈ E, ∀ I : Seg, I.Hit z →
      (∃ k ∈ E, I.Hit (x k)) → I.Hit (x b) ∨ I.Hit (x c) := by
  obtain ⟨b₀, hb₀, hbz⟩ := hl
  obtain ⟨c₀, hc₀, hzc⟩ := hr
  have hL : (E.filter fun k => x k ≤ z).Nonempty :=
    ⟨b₀, mem_filter.mpr ⟨hb₀, hbz⟩⟩
  have hR : (E.filter fun k => z ≤ x k).Nonempty :=
    ⟨c₀, mem_filter.mpr ⟨hc₀, hzc⟩⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ x hL
  obtain ⟨c,hc,hmin⟩ := exists_min_image _ x hR
  refine ⟨b, (mem_filter.mp hb).1, c, (mem_filter.mp hc).1, ?_⟩
  rintro I hz ⟨k, hk, hx⟩
  rcases le_total (x k) z with h | h
  · exact Or.inl ⟨hx.1.trans (hmax k (mem_filter.mpr ⟨hk,h⟩)),
      (mem_filter.mp hb).2.trans hz.2⟩
  · exact Or.inr ⟨hz.1.trans (mem_filter.mp hc).2,
      (hmin k (mem_filter.mpr ⟨hk,h⟩)).trans hx.2⟩

namespace Labels
variable (A : Labels s R m L) {i j k a W b c : ℕ}

/-- When the mark is outside the target's vertical projection, the side
facing that projection supplies mass at least 4W of strict vertical spans. -/
theorem side_spans (hW : 1 < W) (hr : A.rem i = W)
    (hc : (R i).VCross (R j)) (hn : ¬ (R j).Y.Hit (A.mark i))
    (he : start W (A.label i) = a) :
    ∃ y, 4*W ≤ (∑ k ∈ A.side W a (A.markPoint i) y, m k) ∧
      ∀ k ∈ A.side W a (A.markPoint i) y, (R k).Y.Spans (R j).Y := by
  have hpass := A.mark_pass hr hW
  unfold Pass at hpass
  rw [he] at hpass
  rcases lt_or_ge (A.mark i) (R j).Y.lo with h | h
  · refine ⟨(R i).Y.hi, hpass.2.1, fun k hk => ?_⟩
    obtain ⟨_, _, hp, hy⟩ := mem_filter.mp hk
    exact ⟨hp.2.1.trans_lt h, hc.1.2.trans_le hy.2⟩
  · have h' : (R j).Y.hi < A.mark i := lt_of_not_ge fun hle => hn ⟨h, hle⟩
    refine ⟨(R i).Y.lo, hpass.2.2, fun k hk => ?_⟩
    obtain ⟨_, _, hp, hy⟩ := mem_filter.mp hk
    exact ⟨hy.1.trans_lt hc.1.1, h'.trans_le hp.2.2⟩

def crossings (j a W : ℕ) :=
  s.filter fun k => (R k).VCross (R j) ∧ Cell a W (A.label k)

theorem witness_in (hb : b ∈ A.crossings j a W) : (R j).X.Hit (A.x b) :=
  hits_of_span (mem_filter.mp hb).2.1.2 (A.spec b (mem_filter.mp hb).1).1

/-- A predecessor through z between two witnesses reaches some witness.
For a crossing use its own witness. Otherwise the horizontal projection
reaches at least one side of the target, including when it ties that side. -/
theorem reaches_witness {z : ℝ} (hb : b ∈ A.crossings j a W)
    (hc : c ∈ A.crossings j a W) (hbz : A.x b ≤ z) (hzc : z ≤ A.x c)
    (hk : k ∈ s) (hl : Cell a W (A.label k)) (hx : (R k).X.Hit z)
    (hy : (R k).Y.Spans (R j).Y) :
    ∃ d ∈ A.crossings j a W, (R k).X.Hit (A.x d) := by
  by_cases h : (R j).X.Spans (R k).X
  · exact ⟨k, mem_filter.mpr ⟨hk, ⟨hy, h⟩, hl⟩, (A.spec k hk).1⟩
  · rcases le_or_gt (R k).X.lo (R j).X.lo with h' | h'
    · exact ⟨b, hb, h'.trans (A.witness_in hb).1, hbz.trans hx.2⟩
    · have h'' : (R j).X.hi ≤ (R k).X.hi := le_of_not_gt fun ht => h ⟨h', ht⟩
      exact ⟨c, hc, hx.1.trans hzc, (A.witness_in hc).2.trans h''⟩

/-- A contributing rectangle hits one of the two extreme witnesses.
The contrary assumption puts the mark strictly between those witnesses.
All the side-test predecessors then hit one of the same two nearest
witnesses, each having predecessor mass strictly less than 2W. -/
theorem reaches_extreme (hj : j ∈ s) (hW : W ∈ scales L) (hw : 1 < W)
    (ha : W ∣ a) (ht : A.label j < a+2*W)
    (hb : b ∈ A.crossings j a W) (hc : c ∈ A.crossings j a W)
    (hi : i ∈ A.crossings j a W) (hb' : A.x b ≤ A.x i) (hc' : A.x i ≤ A.x c)
    (hr : A.rem i = W) (hn : ¬ (R j).Y.Hit (A.mark i)) :
    (R i).X.Hit (A.x b) ∨ (R i).X.Hit (A.x c) := by
  by_contra hmiss
  obtain ⟨his, hcross, hlabel⟩ := mem_filter.mp hi
  have hxi := (A.spec i his).1
  let z := (A.markPoint i).1
  have hxz : (R i).X.Hit z := (A.mark_in i).1
  have hbz : A.x b ≤ z := by
    have hlt : A.x b < (R i).X.lo :=
      lt_of_not_ge fun h => hmiss (Or.inl ⟨h, hb'.trans hxi.2⟩)
    exact hlt.le.trans hxz.1
  have hzc : z ≤ A.x c := by
    have hlt : (R i).X.hi < A.x c :=
      lt_of_not_ge fun h => hmiss (Or.inr ⟨hxi.1.trans hc', h⟩)
    exact hxz.2.trans hlt.le
  obtain ⟨f,hf,g,hg,hreach⟩ := nearest (A.crossings j a W) A.x z
    ⟨b,hb,hbz⟩ ⟨c,hc,hzc⟩
  have hwit (d) (hd : d ∈ A.crossings j a W) :
      (∑ k ∈ A.through j a W (A.x d), m k) < 2*W := by
    obtain ⟨hds,hcr,hcell⟩ := mem_filter.mp hd
    exact A.witness_bound hds hj hcr hW ha hcell ht
  have he := cell_unique (start_dvd W (A.label i)) ha (in_start (scale_pos hW) _) hlabel
  obtain ⟨y,hm,hs⟩ := A.side_spans hw hr hcross hn he
  have hlim := Nat.add_lt_add (hwit f hf) (hwit g hg)
  have hbad : 4*W < 2*W+2*W := by
    refine lt_of_le_of_lt (hm.trans (sum_cover m ?_)) hlim
    intro k hk
    have hy := hs k hk
    obtain ⟨hks,hl,hp,_⟩ := mem_filter.mp hk
    have he' := A.reaches_witness hb hc hbz hzc hks hl hp.1 hy
    rcases hreach (R k).X hp.1 he' with hx | hx
    · exact Or.inl (mem_filter.mpr ⟨hks,hy,hx,hl⟩)
    · exact Or.inr (mem_filter.mpr ⟨hks,hy,hx,hl⟩)
  omega

end Labels
end MWISR.Geo
