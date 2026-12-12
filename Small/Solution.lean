module

public import Small.Bridge

@[expose] public section

/-!
# Short-list solver

Use the grid of the supplied list after erasing labels of zero profit.
The vertical ranks and comparison packing enter only in the proof.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

variable {B : Problem} {p : Plan B} {D : PackingGrid.Plane} {U I V S : Ids}
  {rank : Span → ℕ} {T : Finset Box} {n : ℕ} {θ : ℝ}

def factor (p : Plan B) (n : ℕ) : ℝ := 1 - (n : ℝ) / p.q

theorem factor_le (p : Plan B) (n : ℕ) : factor p n ≤ 1 :=
  sub_le_self _ (div_nonneg (Nat.cast_nonneg _) p.positive.le)

/-- The additive loss argument does not divide by the weight of a packing. -/
theorem factor_step {x y : ℝ} (h : y ≤ x) (bill : (p.q : ℝ) * (x-y) ≤ x) (n : ℕ) :
    factor p (n+1) * x ≤ factor p n * y := by
  have eq (a z : ℝ) : (p.q : ℝ) * ((1 - a / p.q) * z) = p.q*z - a*z := by
    rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ p.positive.ne',sub_mul]
  apply le_of_mul_le_mul_left _ p.positive
  unfold factor
  rw [eq,eq,Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

theorem search_works (b : Valid B D U rank) (v : V ⊆ live B U) (g : On B p.grid V)
    (s : I ⊆ V) (pack : Pack B I) (en : Enough n (I \ B.prot).card) :
    ∃ Y ∈ search p n V, Layer.preserves B.w (factor p n) I Y := by
  induction n generalizing V I with
  | zero =>
    exact pass_retain (base_works b (v.trans (live_sub _ _)) g p.board s pack en.zero
      (factor_le p 0))
  | succ n ih =>
    have sub := v.trans (live_sub _ _)
    rw [search]
    apply pass_retain
    by_cases few : (I \ B.prot).card ≤ 1
    · obtain ⟨Y,hy,e⟩ := base_works b sub g p.board s pack few (factor_le p (n+1))
      exact ⟨Y,mem_union_left _ hy,e⟩
    obtain ⟨T,ht,w⟩ := good_trial b (g.sub s) (s.trans v) pack (by omega)
    have all : ∀ C ∈ parts B V T,
        ∃ Y ∈ search p n C, Layer.preserves B.w (factor p n) (I ∩ C) Y := by
      intro C hc
      exact ih ((part_sub hc).trans v) (g.sub (part_sub hc)) inter_subset_right
        (pack.mono inter_subset_left) (w.fewer b sub hc en)
    obtain ⟨Y,hy,h⟩ := combine_works (search_legal p n) (parts_apart B V T) all
    rw [parts_cover] at h
    refine ⟨Y,mem_union_right _ (mem_biUnion.mpr ⟨T,ht,hy⟩),?_,?_⟩
    · exact (factor_step (Nat.cast_le.mpr (total_sub _ _ inter_subset_left))
        (w.lost_total b sub s) n).trans h.1
    rw [← w.intact_total b sub s]
    exact h.2

def compute (B : Problem) (θ : ℝ) : Layer.Solver := fun S =>
  let V := live B S
  search (plan B V θ) (depth V) V

theorem run_pos (b : Valid B D U rank) (hp : 0 < θ) :
    Layer.ShortLists D U B.w θ (compute B θ) := by
  constructor
  · intro S su I hi
    obtain ⟨s,p⟩ := search_legal (plan B (live B S) θ) (depth (live B S)) (live B S) I hi
    have t := s.trans (live_sub _ _)
    exact ⟨t,(b.pack (t.trans su)).mp p⟩
  intro S su I si packed
  let V := live B S
  let p := plan B V θ
  have onlist : On B p.grid V := list_grid _ _
  have sub : live B I ⊆ V := live_mono B si
  have pack := ((b.pack (si.trans su)).mpr packed).mono (live_sub B I)
  have en : Enough (depth V) (live B I \ B.prot).card :=
    enough_start (card_le_card (sdiff_subset.trans sub))
  obtain ⟨Y,hy,g⟩ := search_works b (live_mono B su) onlist sub pack en
  have discount : 1 - θ ≤ factor p (depth V) := sub_le_sub_left (depth_charge V hp) _
  refine ⟨Y,hy,?_,?_⟩
  · rw [← total_live B I false]
    exact (mul_le_mul_of_nonneg_right discount (Nat.cast_nonneg _)).trans g.1
  rw [← total_live B I true]
  exact g.2

theorem run (b : Valid B D U rank) (hp : 0 < θ) (_hq : θ < 1/2) :
    Layer.ShortLists D U B.w θ (compute B θ) :=
  run_pos b hp

end Short
