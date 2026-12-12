module

public import AxisParallelGuillotineCuts.Analysis.Geometry.Guillotine
public import AxisParallelGuillotineCuts.Analysis.Geometry.Intervals
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
def mix (a b t : ℝ) : ℝ := (1 - t) * a + t * b
private theorem mix_strict {a b t u : ℝ} (h : a < b) (htu : t < u) :
    mix a b t < mix a b u := by
  dsimp [mix]
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr htu)]

/-- Consecutive units of a nondecreasing integer-valued prefix rank can be placed
in strictly ordered, positive-length intervals inside its endpoint gaps. -/
theorem placePriceIntervals (E : Finset ℝ) (T : ℝ → ℕ) (hT : Monotone T) (k : ℕ)
    (low : ∃ e ∈ E, T e = 0) (high : ∃ e ∈ E, k ≤ T e) :
    ∃ J : Fin k → PriceInterval,
      (∀ i j, i < j → (J i).hi < (J j).lo) ∧
      (∀ i e, e ∈ E → T e ≤ i.val → e < (J i).lo) ∧
      (∀ i e, e ∈ E → i.val < T e → (J i).hi < e) := by
  classical
  let A (i : Fin k) := E.filter (fun e => T e ≤ i.val)
  let B (i : Fin k) := E.filter (fun e => i.val < T e)
  have ane (i : Fin k) : (A i).Nonempty := by
    obtain ⟨e, he, hz⟩ := low
    exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [hz]⟩⟩
  have bne (i : Fin k) : (B i).Nonempty := by
    obtain ⟨e, he, ht⟩ := high
    exact ⟨e, Finset.mem_filter.mpr ⟨he, lt_of_lt_of_le i.isLt ht⟩⟩
  let l (i : Fin k) := (A i).max' (ane i)
  let r (i : Fin k) := (B i).min' (bne i)
  have lm (i : Fin k) : l i ∈ A i := Finset.max'_mem _ _
  have rm (i : Fin k) : r i ∈ B i := Finset.min'_mem _ _
  have gap (i : Fin k) : l i < r i := by
    by_contra! h
    exact (not_lt_of_ge (le_trans (hT h) (Finset.mem_filter.mp (lm i)).2))
      (Finset.mem_filter.mp (rm i)).2
  have lmono {i j : Fin k} (h : i ≤ j) : l i ≤ l j := by
    exact Finset.le_max' (A j) (l i) (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (lm i)).1, (Finset.mem_filter.mp (lm i)).2.trans (show i.val ≤ j.val from h)⟩)
  have rmono {i j : Fin k} (h : i ≤ j) : r i ≤ r j := by
    exact Finset.min'_le (B i) (r j) (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (rm j)).1, lt_of_le_of_lt (show i.val ≤ j.val from h) (Finset.mem_filter.mp (rm j)).2⟩)
  let w (i : Fin k) (q : ℝ) := (2 * (i.val : ℝ) + q) / (2 * (k : ℝ) + 2)
  have den : 0 < 2 * (k : ℝ) + 2 := by positivity
  have wpos (i : Fin k) : 0 < w i 1 := by dsimp [w]; positivity
  have wlt (i : Fin k) : w i 2 < 1 := by
    have hik : (i.val : ℝ) < k := by exact_mod_cast i.isLt
    dsimp [w]
    apply (div_lt_iff₀ den).mpr
    linarith
  have w12 (i : Fin k) : w i 1 < w i 2 := by
    dsimp [w]
    exact div_lt_div_of_pos_right (by linarith) den
  let J (i : Fin k) : PriceInterval :=
    ⟨mix (l i) (r i) (w i 1), mix (l i) (r i) (w i 2), mix_strict (gap i) (w12 i)⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i j hij
    have hle := le_of_lt hij
    have hik : (i.val + 1 : ℕ) ≤ j.val := hij
    have hr : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hik
    have hw : w i 2 < w j 1 := by
      dsimp [w]
      exact div_lt_div_of_pos_right (by linarith) den
    have hlow : 0 ≤ 1 - w i 2 := by linarith [wlt i]
    have hhigh : 0 ≤ w i 2 := le_of_lt (lt_trans (wpos i) (w12 i))
    apply lt_of_le_of_lt _ (mix_strict (gap j) hw)
    exact add_le_add (mul_le_mul_of_nonneg_left (lmono hle) hlow)
      (mul_le_mul_of_nonneg_left (rmono hle) hhigh)
  · intro i e he h
    have hl : e ≤ l i := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨he, h⟩)
    have hx := mix_strict (gap i) (wpos i)
    simpa [J, mix] using lt_of_le_of_lt hl (by simpa [mix] using hx : l i < mix (l i) (r i) (w i 1))
  · intro i e he h
    have hr : r i ≤ e := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨he, h⟩)
    have hx := mix_strict (gap i) (wlt i)
    simpa [J, mix] using lt_of_lt_of_le (by simpa [mix] using hx : mix (l i) (r i) (w i 2) < r i) hr

noncomputable section
open Classical

/-- Rectangles whose right side has already passed the sweep line. -/
def prefixFamily (F : Finset Box) (x : ℝ) : Finset Box := F.filter (fun r => r.right ≤ x)

/-- The optimum as the sweep line proceeds from left to right. -/
def prefixRank (F : Finset Box) (x : ℝ) := g (prefixFamily F x)

private theorem prefix_mono (F : Finset Box) : Monotone (prefixRank F) := by
  intro x y hxy
  exact g_mono (fun r hr => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hr).1, ((Finset.mem_filter.mp hr).2).trans hxy⟩)

private theorem prefix_le (F : Finset Box) (x : ℝ) : prefixRank F x ≤ g F :=
  g_mono (Finset.filter_subset _ _)

def edges (F : Finset Box) : Finset ℝ := F.image Rect.left ∪ F.image Rect.right

private theorem left_edge {F : Finset Box} {r : Box} (h : r ∈ F) : r.left ∈ edges F :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

private theorem right_edge {F : Finset Box} {r : Box} (h : r ∈ F) : r.right ∈ edges F :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private theorem prefix_extremes {F : Finset Box} (hn : F.Nonempty) :
    (∃ e ∈ edges F, prefixRank F e = 0) ∧ (∃ e ∈ edges F, g F ≤ prefixRank F e) := by
  obtain ⟨r,hr⟩ := hn
  have ne : (edges F).Nonempty := ⟨r.left, left_edge hr⟩
  let a := (edges F).min' ne
  let b := (edges F).max' ne
  refine ⟨⟨a, Finset.min'_mem _ _, ?_⟩, ⟨b, Finset.max'_mem _ _, ?_⟩⟩
  · have h : prefixFamily F a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hm, hw⟩ := Finset.mem_filter.mp hq
      have hleft : a ≤ q.left := Finset.min'_le _ _ (left_edge hm)
      exact (not_lt_of_ge (hw.trans hleft)) q.width_pos
    simp [prefixRank,h]
  · apply g_mono
    intro q hq
    exact Finset.mem_filter.mpr ⟨hq, Finset.le_max' _ _ (right_edge hq)⟩

/-- The optimum in any occupied strip can be joined to the prefix immediately
preceding the leftmost rectangle of that strip. -/
private theorem prefix_pack {F S : Finset Box} (sub : S ⊆ F) {l r : ℝ}
    (lo : ∀ q ∈ S, l ≤ q.left) (hi : ∀ q ∈ S, q.right ≤ r) (hlr : l ≤ r) :
    prefixRank F l + g S ≤ prefixRank F r := by
  apply le_trans (g_join_vert (A := prefixFamily F l) (B := S) l
    (fun q hq => (Finset.mem_filter.mp hq).2) lo)
  apply g_mono
  intro q hq
  rcases Finset.mem_union.mp hq with hp | hs
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.trans hlr⟩
  · exact Finset.mem_filter.mpr ⟨sub hs, hi q hs⟩

private theorem extremal_boxes {S : Finset Box} (hs : S.Nonempty) :
    ∃ l ∈ S, ∃ r ∈ S, (∀ q ∈ S, l.left ≤ q.left) ∧ (∀ q ∈ S, q.right ≤ r.right) := by
  have ln := hs.image (f := Rect.left)
  have rn := hs.image (f := Rect.right)
  obtain ⟨l,hl,eq₁⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Rect.left) ln)
  obtain ⟨r,hr,eq₂⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image Rect.right) rn)
  refine ⟨l,hl,r,hr,?_,?_⟩
  · intro q hq
    rw [eq₁]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
  · intro q hq
    rw [eq₂]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)

private theorem rank_sandwich {F S : Finset Box} (sub : S ⊆ F) {a b : ℕ} (ab : a ≤ b)
    (lo : ∀ q ∈ S, a ≤ prefixRank F q.left) (hi : ∀ q ∈ S, prefixRank F q.right ≤ b) :
    a + g S ≤ b := by
  rcases S.eq_empty_or_nonempty with he | hs
  · simpa [he] using ab
  · obtain ⟨l,hl,r,hr,hlo,hhi⟩ := extremal_boxes hs
    have h := prefix_pack sub hlo hhi (l.width_pos.le.trans (hhi l hl))
    exact (Nat.add_le_add_right (lo l hl) _).trans (h.trans (hi r hr))

private theorem strip_card {F : Finset Box} {J : Fin (g F) → PriceInterval}
    (hlow : ∀ i e, e ∈ edges F → prefixRank F e ≤ i.val → e < (J i).lo)
    (hhigh : ∀ i e, e ∈ edges F → i.val < prefixRank F e → (J i).hi < e)
    (a b : ℝ) :
    g (stripFamily F a b) ≤
      (Finset.univ.filter (fun i => (J i).InStrip a b)).card := by
  let S := stripFamily F a b
  change g S ≤ _
  rcases S.eq_empty_or_nonempty with he | hs
  · simp [he]
  obtain ⟨l,hl,r,hr,hlo,hhi⟩ := extremal_boxes hs
  have hm (q : Box) (hq : q ∈ S) : q ∈ F ∧ a ≤ q.left ∧ q.right ≤ b :=
    Finset.mem_filter.mp hq
  have capacity := prefix_pack (F := F) (S := S) (fun _ h => (hm _ h).1) hlo hhi
    (l.width_pos.le.trans (hhi l hl))
  have limit := capacity.trans (prefix_le F r.right)
  let f (i : Fin (g S)) : Fin (g F) :=
    ⟨prefixRank F l.left + i.val, (Nat.add_lt_add_left i.isLt _).trans_le limit⟩
  have fmem (i : Fin (g S)) : (J (f i)).InStrip a b := by
    refine ⟨(hm l hl).2.1.trans (le_of_lt (hlow _ _ (left_edge (hm l hl).1) ?_)),
      (le_of_lt (hhigh _ _ (right_edge (hm r hr).1) ?_)).trans (hm r hr).2.2⟩
    · exact Nat.le_add_right _ _
    · exact (Nat.add_lt_add_left i.isLt _).trans_le capacity
  have hinj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  let t := Finset.univ.filter (fun i => (J i).InStrip a b)
  have hsub : Finset.univ.image f ⊆ t := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fmem _⟩
  have hcard := Finset.card_le_card hsub
  simpa [t, Finset.card_image_of_injective _ hinj] using hcard


/-- Remove the leftmost hit interval.  Rectangles on its left use only ranks up
to that interval, and rectangles on its right start at the next rank. -/
private theorem hit_budget_aux {F : Finset Box} {J : Fin (g F) → PriceInterval}
    (hlow : ∀ i e, e ∈ edges F → prefixRank F e ≤ i.val → e < (J i).lo)
    (hhigh : ∀ i e, e ∈ edges F → i.val < prefixRank F e → (J i).hi < e)
    (H : Finset (Fin (g F))) :
    ∀ (a : ℕ), a ≤ g F → (∀ i ∈ H, a ≤ i.val) →
      ∀ S : Finset Box, S ⊆ F → Slicable (fun r => r ∈ S) →
      (∀ r ∈ S, a ≤ prefixRank F r.left) →
      (∀ i ∈ H, ∃ x, (J i).Hit x ∧ ∀ r ∈ S, r.right ≤ x ∨ x ≤ r.left) →
      a + S.card + H.card ≤ g F := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro a ha ah S sub slices lo hits
    rcases H.eq_empty_or_nonempty with he | ne
    · have h := rank_sandwich sub ha lo (fun r _ => prefix_le F r.right)
      have hs := le_g (Finset.Subset.refl S) slices
      simp only [he, Finset.card_empty, Nat.add_zero]
      omega
    let i := H.min' ne
    have hi : i ∈ H := Finset.min'_mem _ _
    have hai := ah i hi
    obtain ⟨x,hx,avoid⟩ := hits i hi
    let L := S.filter (fun r => r.right ≤ x)
    let R := S.filter (fun r => ¬ r.right ≤ x)
    have part : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
    have subL : L ⊆ S := Finset.filter_subset _ _
    have subR : R ⊆ S := Finset.filter_subset _ _
    have hL : a + L.card ≤ i.val := by
      have hlCap := rank_sandwich (subL.trans sub) hai (fun r hr => lo r (subL hr)) (by
        intro r hr
        by_contra! bad
        have hz := hhigh i r.right (right_edge (sub (subL hr))) bad
        have hrx : r.right ≤ x := (Finset.mem_filter.mp hr).2
        exact (not_lt_of_ge hrx) (lt_trans hx.2 hz))
      have hlSave := le_g (Finset.Subset.refl L) (slicable_restrict slices (fun _ h => subL h))
      omega
    have hRrank (r : Box) (hr : r ∈ R) : i.val + 1 ≤ prefixRank F r.left := by
      have hrx := (avoid r (subR hr)).resolve_left (Finset.mem_filter.mp hr).2
      by_contra! bad
      have hz := hlow i r.left (left_edge (sub (subR hr))) (by omega)
      exact (not_lt_of_ge hrx) (lt_trans hz hx.1)
    have others (j : Fin (g F)) (hj : j ∈ H.erase i) : i.val + 1 ≤ j.val := by
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
      have hle : i.val ≤ j.val := Finset.min'_le _ _ hmem
      have hv : j.val ≠ i.val := fun h => hne (Fin.ext h)
      omega
    have hR := ih (H.erase i) (Finset.erase_ssubset hi) (i.val + 1) i.isLt others R
      (subR.trans sub) (slicable_restrict slices (fun _ h => subR h)) hRrank (by
        intro j hj
        obtain ⟨y,hy,hok⟩ := hits j (Finset.mem_of_mem_erase hj)
        exact ⟨y,hy,fun r hr => hok r (subR hr)⟩)
    have hc := Finset.card_erase_add_one hi
    omega

/-- The price intervals exist for every finite guillotine instance, including the
empty instance. Endpoints of the original rectangles avoid the closed intervals. -/
theorem priceCertificate_nonempty (F : Finset Box) : Nonempty (PriceCertificate F) := by
  classical
  rcases F.eq_empty_or_nonempty with he | hn
  · subst F
    have impossible (i : Fin (g ∅)) : False := by simpa using i.isLt
    refine ⟨⟨fun i => (impossible i).elim, fun i => (impossible i).elim,
      fun i => (impossible i).elim, fun i => (impossible i).elim, ?_, ?_⟩⟩
    · intro a b
      simp [stripFamily]
    · intro S sub _ H _
      have hs : S = ∅ := Finset.subset_empty.mp sub
      have hh : H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i => (impossible i).elim)
      simp [hs, hh]
  obtain ⟨hl,hr⟩ := prefix_extremes hn
  obtain ⟨J,ordered,lower,upper⟩ := placePriceIntervals (edges F) (prefixRank F)
    (prefix_mono F) (g F) hl hr
  refine ⟨⟨J, ordered, ?_, ?_, strip_card lower upper, ?_⟩⟩
  · have free (i : Fin (g F)) (e : ℝ) (he : e ∈ edges F) : e < (J i).lo ∨ (J i).hi < e := by
      rcases le_or_gt (prefixRank F e) i.val with h | h
      · exact Or.inl (lower i e he h)
      · exact Or.inr (upper i e he h)
    intro i r h
    exact ⟨free i _ (left_edge h), free i _ (right_edge h)⟩
  · intro i
    obtain ⟨a,ha,hta⟩ := hl
    obtain ⟨b,hb,htb⟩ := hr
    have ax := lower i a ha (by omega)
    have xb := upper i b hb (lt_of_lt_of_le i.isLt htb)
    constructor
    · rcases Finset.mem_union.mp ha with h | h
      · obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp h
        exact ⟨r,hr,eq ▸ ax⟩
      · obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp h
        exact ⟨r,hr,r.width_pos.trans (eq ▸ ax)⟩
    · rcases Finset.mem_union.mp hb with h | h
      · obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp h
        exact ⟨r,hr,lt_trans (eq ▸ xb) r.width_pos⟩
      · obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp h
        exact ⟨r,hr,eq ▸ xb⟩
  · intro S sub slices H hits
    simpa using hit_budget_aux lower upper H 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      S sub slices (fun _ _ => Nat.zero_le _) hits

/-- Every finite family admits the manuscript's disjoint
price intervals, uniformly over all strips, saved subsets, and choices of
avoided cut positions in the hit intervals. No packing assumption is needed. -/
theorem prefix_price_intervals (F : Finset Box) :
    ∃ J : Fin (g F) → PriceInterval,
      (∀ i j, i < j → (J i).hi < (J j).lo) ∧
      (∀ a b, g (stripFamily F a b) ≤ (Finset.univ.filter
        (fun i => (J i).InStrip a b)).card) ∧
      (∀ (S : Finset Box), S ⊆ F → Slicable (fun r => r ∈ S) →
        ∀ H : Finset (Fin (g F)),
        (∀ i ∈ H, ∃ x, (J i).Hit x ∧ ∀ r ∈ S, r.right ≤ x ∨ x ≤ r.left) →
        S.card + H.card ≤ g F) := by
  obtain ⟨cert⟩ := priceCertificate_nonempty F
  exact ⟨cert.interval, cert.ordered, cert.strip, cert.loss⟩

end
end AxisParallelGuillotineCuts.Guillotine
