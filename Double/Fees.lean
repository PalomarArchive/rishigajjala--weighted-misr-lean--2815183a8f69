module

public import Double.Witness

@[expose] public section

/-! The two charges at a single box. -/
noncomputable section
open Classical Finset
namespace CutCount

variable {S : Scene} {A B : Side} {i : ℕ} {p : HSupport} {L : ℝ} {I : Finset ℕ}

abbrev portion (I : Finset ℕ) (P : ℕ → Prop) := I.filter P

lemma portion_sub (I : Finset ℕ) (P : ℕ → Prop) : portion I P ⊆ I := filter_subset _ _

lemma portion_get {I : Finset ℕ} {P : ℕ → Prop} (h : i ∈ portion I P) : P i :=
  (mem_filter.mp h).2

def owned (S : Scene) (A : Side) (p : HSupport) : Finset ℕ :=
  S.events.filter (fun i => A.owner i = p)

lemma live (hi : i ∈ owned S A p) : i ∈ S.events := (mem_filter.mp hi).1
lemma where_is (hi : i ∈ owned S A p) : A.owner i = p := (mem_filter.mp hi).2

lemma on_line (a : Ready L S A) (hi : i ∈ owned S A p) : S.y i ∈ p.lines :=
  (where_is hi) ▸ a.hit_line i (live hi)

lemma event_bill (a : Ready L S A) (hi : i ∈ owned S A p) : S.w i ≤ p.cap :=
  (where_is hi) ▸ a.event_cap i (live hi)

/-- Fixing a vertical abscissa that lies in every rectangle allows just
one rectangle per supporting line. -/
lemma fixed_x_count (pk : Packing S) (a : Ready L S A)
    (hp : p ∈ A.boxes) (sub : I ⊆ owned S A p)
    (z : ℝ) (hits : ∀ i ∈ I, (S.rect i).X.hit z) :
    (I.card : ℝ) ≤ L := by
  have less : I.card ≤ (p.lines).card := by
    apply card_le_card_of_injOn S.y (fun i hi => on_line a (sub hi))
    intro i hi j hj eq
    have yj : (S.rect j).Y.hit (S.y i) := eq.symm ▸ (pk.point j (live (sub hj))).2
    exact pk.unique _ (pk.sub (live (sub hi))) _ (pk.sub (live (sub hj))) z (S.y i)
      ⟨hits i hi, (pk.point i (live (sub hi))).2⟩ ⟨hits j hj, yj⟩
  exact le_trans (by exact_mod_cast less) ((a.tested _ hp).size)

lemma one_gap_fee (h : 1 ≤ L) (pk : Packing S) (a : Ready L S A)
    (hp : p ∈ A.boxes) {g : Span} (hg : g ∈ marks S p) :
    Pays (owned S A p) S.w (fun i => g.closed (S.x i))
      (p.cap + 2 * (L * p.cap)) := by
  have T := a.tested p hp
  have h₀ := (a.tested _ hp).nonneg
  have inside : Pays (owned S A p) S.w (fun i => (S.rect i).X.within g) (p.cap) := by
    intro I sub hs
    apply le_trans _ (T.gap_cap g ((certified pk T).clear g hg).1 ((certified pk T).clear g hg).2)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      have hv := a.event_fit _ (live (sub hi))
      rw [where_is (sub hi)] at hv
      exact mem_filter.mpr ⟨pk.sub (live (sub hi)),hv,hs i hi⟩
    · exact fun j hj _ => pk.nonneg _ (mem_filter.mp hj).1
  have straddle : Pays (owned S A p) S.w (fun i => (S.rect i).X.hasEnd g)
      (2 * (L * p.cap)) := by
    intro I sub hs
    have cnt : (({g.lo, g.hi} : Finset ℝ).card : ℝ) ≤ 2 := by
      have cl := card_insert_le g.lo ({g.hi} : Finset ℝ)
      rw [card_singleton] at cl
      exact_mod_cast cl
    apply group_flat (fun i z => (S.rect i).X.hit z)
      (fun i hi => pk.positive (live (sub hi))) _ cnt (mul_nonneg (by linarith) h₀)
    · intro z _
      have H := (filter_subset (fun i => (S.rect i).X.hit z) I).trans sub
      apply sum_by_card (fun i hi => event_bill a (H hi)) h₀
      exact fixed_x_count pk a hp H z (fun _ hi => (mem_filter.mp hi).2)
    · intro i hi
      rcases hs i hi with l|r
      · exact ⟨g.lo, by simp, l⟩
      · exact ⟨g.hi, by simp, r⟩
  intro I sub hs
  apply (inside.either straddle) _ sub
  intro i hi
  by_cases he : (S.rect i).X.hasEnd g
  · exact .inr he
  · exact .inl (Span.claimGap (pk.point _ (live (sub hi))).1 (hs i hi) he)

lemma gap_fee (h : 1 ≤ L) (pk : Packing S) (a : Ready L S A)
    (hp : p ∈ A.boxes) :
    Pays (owned S A p) S.w (atGap S A)
      (2 * L * (p.cap + 2 * (L * p.cap))) := by
  intro I sub hs
  have h₀ := (a.tested _ hp).nonneg
  have pos : 0 < L := by linarith
  have T := a.tested p hp
  apply group_flat (fun i (g : Span) => g.closed (S.x i))
    (fun i hi => pk.positive (live (sub hi))) _
    (mark_count h pk T) (by positivity)
  · intro g hg
    apply one_gap_fee h pk a hp hg _ ((filter_subset _ _).trans sub)
    exact fun _ hi => (mem_filter.mp hi).2
  · intro i hi
    rw [← where_is (sub hi)]
    exact hs i hi

lemma boundary_fee (h : 1 ≤ L) (pk : Packing S) (a : Ready L S A)
    (b : Ready L S.turn B) (hp : p ∈ A.boxes) :
    Pays (owned S A p) S.w (atBoundary S A B)
      ((4*L) * (L * (L * (L * p.cap)))) := by
  intro I sub hs
  have h₀ := (a.tested _ hp).nonneg
  have pos : 0 < L := by linarith
  have hw := fun (i : ℕ) (hi : i ∈ I) => pk.positive (live (sub hi))
  apply group_flat (fun i z => (B.owner i).box.hit (S.y i) z)
    hw _ (few_ends h pk (a.tested _ hp)) (by positivity)
  · intro z _
    let J := portion I fun i => (B.owner i).box.hit (S.y i) z
    have sj : J ⊆ I := portion_sub _ _
    apply group_flat (fun i y => S.y i = y) (I := J)
      (fun i hi => hw i (sj hi)) (fun i hi => ⟨_, on_line a (sub (sj hi)),rfl⟩)
      ((a.tested _ hp).size) (by positivity)
    intro y _
    let T := portion J fun i => S.y i = y
    have st : T ⊆ J := portion_sub _ _
    apply group_flat (fun i q => B.owner i = q) (I := T)
      (fun i hi => hw i (sj (st hi))) _ (b.depth y z) (by positivity)
    · intro q hq
      let V := portion T fun i => B.owner i = q
      have sv : V ⊆ T := portion_sub _ _
      have so : V ⊆ owned S A p := sv.trans (st.trans (sj.trans sub))
      apply sum_by_card (fun i hi => event_bill a (so hi)) h₀
      have card₁ : (({y} : Finset ℝ).card : ℝ) ≤ 1 := by simp
      have bd : (V.card : ℝ) ≤ L * 1 := by
        apply grid_bound pk (fun i hi => live (so hi)) ((b.tested q (mem_filter.mp hq).1).size) card₁
        intro i hi
        have line : S.x i ∈ (B.owner i).lines := b.hit_line _ (live (so hi))
        exact ⟨(portion_get hi) ▸ line, mem_singleton.mpr (portion_get (sv hi))⟩
      simpa using bd
    · intro i hi
      have hh := portion_get (st hi)
      rw [portion_get hi] at hh
      exact ⟨_,mem_filter.mpr ⟨b.valid i (live (sub (sj (st hi)))),hh⟩,rfl⟩
  · intro i hi
    obtain ⟨z,hz,pt⟩ := hs i hi
    rw [where_is (sub hi)] at hz
    exact ⟨z,hz,pt⟩

end CutCount
