module

public import Separator.Size

@[expose] public section

/-!
# A short list of face boxes as a balanced separator

The constants are explicit in the face-count bound. Neither the ordinary
nor protected comparison is supplied to the short-list algorithm.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short

def Tiler (d k : ℕ) : Prop :=
  ∀ (gx gy : Finset ℝ) (Q : Box) (S P : Finset Box) (rank : Span → ℕ),
    OnGrid gx gy Q → (∀ R ∈ S ∪ P, OnGrid gx gy R) →
    Pieces Q (S ∪ P) → Disjoint S P → Sweep.Laminar d rank P →
    ∃ F : Finset Box, Sweep.Tiling gx gy Q S P F ∧ F.card ≤ k * (S.card + 1)

theorem separator_bound {d k : ℕ} (hk : 1 ≤ k) (sweep : Tiler d k) (sep : Net.RectSep)
    (gx gy : Finset ℝ) (Q : Box) (O P : Ids) (R : Rect) (w : ℕ → ℝ)
    (rank : Span → ℕ) (q h : ℕ)
    (board : OnGrid gx gy Q) (small : gx.card^2 * gy.card^2 ≤ 2^h) (large : 2 ≤ q)
    (many : 2 ≤ O.card) (pos : ∀ i ∈ O, 0 < w i) (dis : Disjoint O P)
    (fit : ∀ i ∈ O ∪ P, (R i).within Q ∧ OnGrid gx gy (R i))
    (pack : ∀ i ∈ O ∪ P, ∀ j ∈ O ∪ P, (R i).meets (R j) → i = j)
    (bands : Sweep.Laminar d rank (P.image R)) :
    ∃ D, Witness gx gy Q O P R w q (coefficient k * q * (h+1)) D := by
  have hw : ∀ i ∈ O, 0 ≤ w i := fun i hi => (pos i hi).le
  have hN := sample_large h hk large
  have hp : 0 < sampleScale k q h := by omega
  obtain ⟨S,hs,nets⟩ := Sample.two_nets Q R hw small hp
  obtain ⟨grid,pieces,apart⟩ := subpack nets.sub dis fit pack
  obtain ⟨F,tiles,hf⟩ := sweep gx gy Q (S.image R) (P.image R) rank board grid pieces apart bands
  have held : ∀ T ∈ F, 2 * (Sample.hits O R T).card ≤ O.card ∧
      (sampleScale k q h : ℝ) * Sample.bill O R w T ≤ ∑ i ∈ O, w i :=
    fun _ ht => nets.bounds tiles hw many hN
      (fun _ hi _ hj => pack _ (mem_union_left _ hi) _ (mem_union_left _ hj)) ht
  obtain ⟨D,sub,size,bal⟩ := Tile.balance sep tiles
    (fun _ hi => (fit _ (mem_union_left _ hi)).1) (fun T ht => (held T ht).1)
  have hd := separator_size hk large (card_image_le.trans hs) hf size
  refine ⟨D,hd,?_,Sample.intact tiles sub,?_,?_⟩
  · exact fun T ht => ⟨tiles.pieces.sub T (sub ht),tiles.grid T (sub ht)⟩
  · exact Sample.cheap hw (fun T ht => (held T (sub ht)).2) hp (Nat.mul_le_mul_left q hd)
  intro C safe conn
  have half := bal C safe conn
  omega

theorem separatorTheorem (sweep : Sweep.SweepTheorem) (sep : Net.RectSep) :
    SeparatorTheorem := by
  intro d
  obtain ⟨k,hk,tiler⟩ := sweep d
  exact ⟨coefficient k,coefficient_pos hk,separator_bound hk tiler sep⟩

end Short
