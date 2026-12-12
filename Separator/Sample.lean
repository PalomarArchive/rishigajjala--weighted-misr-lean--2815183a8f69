module

public import Short.Model

@[expose] public section

/-!
# Deterministic hitting sets

At each step pick one ordinary member that meets more than a 1/q
fraction of the remaining heavy boxes. After q steps at most half
the heavy boxes are left. The bound on endpoint choices therefore
yields a sample of size q(h+1).
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short.Sample

def hits (O : Ids) (R : Rect) (T : Box) := O.filter fun i => (R i).meets T

def misses (S : Ids) (R : Rect) (T : Box) := ∀ i ∈ S, ¬ (R i).meets T

def heavy (q : ℕ) (O : Ids) (R : Rect) (w : ℕ → ℝ) (T : Box) :=
  (∑ i ∈ O, w i) < (q : ℝ) * ∑ i ∈ hits O R T, w i

variable {O : Ids} {R : Rect} {w : ℕ → ℝ} {q h : ℕ}
  {A : Finset Box}

private theorem greedy (hw : ∀ i ∈ O, 0 ≤ w i) (ha : A.Nonempty)
    (hh : ∀ T ∈ A, heavy q O R w T) :
    ∃ i ∈ O, A.card < q * (A.filter fun T => (R i).meets T).card := by
  by_contra! bound
  have lower := sum_lt_sum_of_nonempty ha (fun T ht => hh T ht)
  have less : (A.card : ℝ) * (∑ i ∈ O, w i) <
      ∑ T ∈ A, (q : ℝ) * ∑ i ∈ hits O R T, w i := by
    simpa only [sum_const,nsmul_eq_mul] using lower
  apply less.not_ge
  unfold hits
  simp only [sum_filter]
  rw [← mul_sum,sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound i hi)) (hw i hi)

/-- The bound after m greedy choices can be written with no divisions. -/
private theorem run (hw : ∀ i ∈ O, 0 ≤ w i)
    (hh : ∀ T ∈ A, heavy q O R w T) (m : ℕ) :
    ∃ S ⊆ O, S.card ≤ m ∧ ∃ B ⊆ A,
      (q+m) * B.card ≤ q * A.card ∧ ∀ T ∈ A, misses S R T → T ∈ B := by
  induction m generalizing A with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,A,Subset.refl _,by simp,fun _ ht _ => ht⟩
  | succ m ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨i,hi,good⟩ := greedy hw ha hh
      let K := A.filter fun T => (R i).meets T
      have sub : A \ K ⊆ A := sdiff_subset
      obtain ⟨S,hS,size,B,hB,num,left⟩ := ih (A := A \ K) (fun T ht => hh T (sub ht))
      refine ⟨insert i S,insert_subset hi hS,(card_insert_le _ _).trans
        (Nat.add_le_add_right size 1),B,hB.trans sub,?_,?_⟩
      · have hpart : (A \ K).card + K.card = A.card :=
          card_sdiff_add_card_eq_card (filter_subset _ _)
        have eq := congrArg (q * ·) hpart
        rw [Nat.mul_add] at eq
        have hb := card_le_card (hB.trans sub)
        have big : A.card < q*K.card := good
        rw [← Nat.add_assoc,Nat.succ_mul]
        exact (Nat.add_le_add num (hb.trans big.le)).trans eq.le
      intro T ht no
      have hmiss : T ∉ K := fun h => no i (mem_insert_self i S) (mem_filter.mp h).2
      exact left T (mem_sdiff.mpr ⟨ht,hmiss⟩) fun j hj => no j (mem_insert_of_mem hj)
    exact ⟨∅,empty_subset _,by simp,∅,empty_subset _,by simp,
      fun T ht => (ha ⟨T,ht⟩).elim⟩

private theorem halve (pos : 0 < q) (hw : ∀ i ∈ O, 0 ≤ w i)
    (hh : ∀ T ∈ A, heavy q O R w T) :
    ∃ S ⊆ O, S.card ≤ q ∧ ∃ B ⊆ A, 2 * B.card ≤ A.card ∧
      ∀ T ∈ A, misses S R T → T ∈ B := by
  obtain ⟨S,hs,size,B,hb,bound,rest⟩ := run hw hh q
  refine ⟨S,hs,size,B,hb,?_,rest⟩
  rw [← Nat.mul_two, Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound pos

private theorem hit_all (pos : 0 < q) (hw : ∀ i ∈ O, 0 ≤ w i)
    (hh : ∀ T ∈ A, heavy q O R w T) (small : A.card ≤ 2^h) :
    ∃ S ⊆ O, S.card ≤ q*(h+1) ∧ ∀ T ∈ A, ¬ misses S R T := by
  induction h generalizing A with
  | zero =>
    obtain ⟨S,hs,size,B,_,bound,rest⟩ := halve pos hw hh
    have empty : ¬B.Nonempty := by
      rw [← card_pos]
      simp only [pow_zero] at small
      omega
    exact ⟨S,hs,by simpa using size,fun T ht no => empty ⟨T,rest T ht no⟩⟩
  | succ h ih =>
    obtain ⟨S,hs,size,B,hb,bound,rest⟩ := halve pos hw hh
    rw [pow_succ'] at small
    have bsmall := Nat.le_of_mul_le_mul_left (bound.trans small) (by decide : 0 < 2)
    obtain ⟨U,hu,sz,hit⟩ := ih (A := B) (fun T ht => hh T (hb ht)) bsmall
    refine ⟨U ∪ S,union_subset hu hs,?_,?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add sz size)
    intro T ht no
    exact hit T (rest T ht (fun i hi => no i (mem_union_right U hi)))
      (fun i hi => no i (mem_union_left S hi))

def from_corners (deflt : Box) (t : (ℝ × ℝ) × (ℝ × ℝ)) : Box :=
  if h : t.1.1 < t.1.2 ∧ t.2.1 < t.2.2 then
    ⟨⟨t.1.1,t.1.2,h.1⟩,⟨t.2.1,t.2.2,h.2⟩⟩
  else deflt

private theorem all_boxes (gx gy : Finset ℝ) (Q : Box) :
    ∃ F : Finset Box, F.card ≤ gx.card^2 * gy.card^2 ∧ ∀ T, OnGrid gx gy T → T ∈ F := by
  let corners := (gx ×ˢ gx) ×ˢ (gy ×ˢ gy)
  refine ⟨corners.image (from_corners Q),card_image_le.trans ?_,?_⟩
  · simp only [corners,card_product,pow_two,le_refl]
  intro T ht
  refine mem_image.mpr ⟨((T.X.lo,T.X.hi),(T.Y.lo,T.Y.hi)),
    mem_product.mpr ⟨mem_product.mpr ht.1,mem_product.mpr ht.2⟩,?_⟩
  simp [from_corners,T.X.proper,T.Y.proper]

theorem net (Q : Box) (R : Rect) (hw : ∀ i ∈ O, 0 ≤ w i)
    {gx gy : Finset ℝ} (grid : gx.card^2 * gy.card^2 ≤ 2^h) (pos : 0 < q) :
    ∃ S ⊆ O, S.card ≤ q*(h+1) ∧ ∀ T, OnGrid gx gy T → misses S R T →
      (q : ℝ) * (∑ i ∈ hits O R T, w i) ≤ ∑ i ∈ O, w i := by
  obtain ⟨F,size,cover⟩ := all_boxes gx gy Q
  let A := F.filter (heavy q O R w)
  have hsmall := (card_filter_le F (heavy q O R w)).trans (size.trans grid)
  obtain ⟨S,hs,small,good⟩ := hit_all pos hw
    (fun _ ht => (mem_filter.mp ht).2) hsmall
  refine ⟨S,hs,small,?_⟩
  intro T g no
  exact not_lt.mp fun h => good T (mem_filter.mpr ⟨cover T g,h⟩) no

end Short.Sample
