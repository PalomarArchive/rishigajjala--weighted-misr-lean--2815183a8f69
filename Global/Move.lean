module

public import Global.Bounds

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

def effort (a : Scale) (j r : ℕ) : ℝ :=
  (2 * (r:ℝ) + 4 * a.D * j) / a.L + a.L / a.Γ

def expense (a : Scale) (r : ℕ) (m w : ℝ) : ℝ :=
  ((r:ℝ) / a.Γ) * m + (a.L / a.Γ) * w

def limit (a : Scale) (j r : ℕ) := j * a.D + r
def counts (H : Finset HSupport) (x y : ℝ) := (H.filter fun p => p.box.hit x y).card
def bill (H : Finset HSupport) := ∑ p ∈ H, p.cap

structure Trace where
  keep : IDSet
  loss : IDSet
  marks : Finset HSupport

/-- Quantities that pass through the recursion. The mass budget pays only
for large boxes, while the packing's own weight pays for small boxes. -/
structure Score (A : Board) (B : Trial) (F : IDSet) (v : Value)
    (j r : ℕ) (Q : Box) (U : IDSet) (R : Trace) : Prop where
  kept : R.keep ⊆ U
  lost : R.loss ⊆ U
  cover : ∀ i ∈ U, i ∈ R.keep ∨ i ∈ R.loss ∨ Mark R.marks (A.rect i) (A.w i)
  geometry : ∀ q ∈ R.marks, Profile A.scale.L F A.rect A.w q ∧ q.box.within Q
  depth : ∀ x y, counts R.marks x y ≤ limit A.scale j r
  direct : A.W R.loss ≤ effort A.scale j r * A.W U
  cap : bill R.marks ≤ expense A.scale r (A.cloud.mass Q) (A.W U)
  value : (1-2*A.scale.α)*A.W R.keep ≤ v j Q

structure Move extends Trace where
  children : Finset Box
  pending : IDSet
  stage : ℕ
  turns : ℕ

structure Step (A : Board) (B : Trial) (F : IDSet) (v : Value)
    (j r : ℕ) (Q : Box) (U : IDSet) (M : Move) : Prop where
  kept : M.keep ⊆ U
  lost : M.loss ⊆ U
  pending : M.pending ⊆ U
  pieces : Pieces Q M.children
  calls : ∀ P ∈ M.children, Call A B F M.stage M.turns P (A.slice M.pending P)
  decrease : M.stage + M.turns < j + r
  stage : M.stage ≤ j
  cover : ∀ i ∈ U, i ∈ M.keep ∨ i ∈ M.loss ∨ Mark M.marks (A.rect i) (A.w i) ∨
    ∃ P ∈ M.children, i ∈ A.slice M.pending P
  geometry : ∀ q ∈ M.marks, Profile A.scale.L F A.rect A.w q ∧ q.box.within Q
  depth : ∀ x y, counts M.marks x y + limit A.scale M.stage M.turns ≤ limit A.scale j r
  direct : A.W M.loss + effort A.scale M.stage M.turns * A.W M.pending ≤
    effort A.scale j r * A.W U
  cap : bill M.marks + expense A.scale M.turns (A.cloud.mass Q) (A.W M.pending) ≤
    expense A.scale r (A.cloud.mass Q) (A.W U)
  value : (1-2*A.scale.α)*A.W M.keep + (∑ P ∈ M.children, v M.stage P) ≤ v j Q

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

lemma effort_nn (h : A.Valid) (j r : ℕ) : 0 ≤ effort A.scale j r := by
  have := h.scales.lp
  have := h.scales.gp
  unfold effort
  positivity

lemma largeStep (h : A.Valid) (b : B.Valid A) (p : A.Packing F A.outer)
    (V : Bellman A B v) (big : BigTheorem) (c : Call A B F j (r+1) Q U)
    (hj : j ≤ A.scale.D) (ne : (B.current j U).Nonempty) (large : ¬Small A B j Q) :
    ∃ M, Step A B F v j (r+1) Q U M := by
  have pj := c.positive (ne.mono (filter_subset _ _))
  obtain ⟨T,t⟩ := big h b p c ne large
  refine ⟨⟨⟨∅,T.loss,T.support⟩,T.children,U,j,r⟩,
    empty_subset _,t.sub,Subset.refl _,t.pieces,?_,?_,le_rfl,?_,t.profile,?_,?_,?_,?_⟩
  · intro P hp
    refine ⟨t.grid _ hp,btrans (t.pieces.sub _ hp) c.sub,(filter_subset _ _).trans c.labels,
      fun _ hi => (mem_filter.mp hi).2,fun _ hi => c.pending _ (mem_filter.mp hi).1,?_⟩
    have lt := (t.halves _ hp).trans_lt c.steps
    rw [pow_succ] at lt
    change (A.slice U P).card < 2^r
    omega
  · exact Nat.lt_succ_self _
  · intro i hi
    rcases t.cover i hi with ⟨P,hp,m⟩|l|m
    · exact .inr (.inr (.inr ⟨P,hp,mem_filter.mpr ⟨hi,m⟩⟩))
    · exact .inr (.inl l)
    · exact .inr (.inr (.inl m))
  · intro x y
    have e : counts T.support x y ≤ 1 := (card_filter_le _ _).trans t.count
    change counts T.support x y + limit A.scale j r ≤ limit A.scale j (r+1)
    unfold limit
    omega
  · apply (add_le_add_left t.cheap _).trans
    unfold effort
    dsimp
    push_cast
    exact le_of_eq (by ring)
  · apply (add_le_add_left t.price _).trans
    unfold expense
    dsimp
    push_cast
    exact le_of_eq (by ring)
  · simpa [Board.W] using V.split j pj hj Q c.grid c.sub _ t.pieces t.four t.grid

lemma smallStep (h : A.Valid) (b : B.Valid A) (p : A.Packing F A.outer)
    (V : Bellman A B v) (small : Bands.PartitionTheorem)
    (c : Call A B F (j+1) r Q U) (hj : j+1 ≤ A.scale.D)
    (ne : (B.current (j+1) U).Nonempty) (sm : Small A B (j+1) Q) :
    ∃ M, Step A B F v (j+1) r Q U M := by
  have pu := c.packing p
  have pj : 0 < j+1 := Nat.succ_pos _
  obtain ⟨Z,z,localBound⟩ := V.small _ pj hj Q c.grid c.sub sm
  let R := Z.problem A B (j+1) Q U
  have vr : Bands.Valid R := z.usable h b p c pj ne
  obtain ⟨T,t⟩ := small R vr
  have pieces : Pieces Q T.terminal := ⟨fun _ hp => (t.reserved _ hp).fit,t.separate⟩
  have balance : A.W R.heavy + A.W R.light = A.W U := Trial.price_sum A B _ U
  have budget : (R.heavy.card : ℝ) * R.L * R.cap ≤ (A.scale.L/A.scale.Γ)*A.W R.heavy :=
    b.budget h pu.sub pj
  have parts : R.light ⊆ U := filter_subset _ _
  refine ⟨⟨⟨R.heavy,T.drop R,T.support⟩,T.terminal,R.light,j,r⟩,
    filter_subset _ _,(filter_subset _ _).trans parts,parts,pieces,?_,?_,Nat.le_succ _,?_,
    fun _ hp => ⟨z.profile h b p c (t.support _ hp),(t.support _ hp).fit⟩,?_,?_,?_,?_⟩
  · intro P hp
    have e := t.reserved _ hp
    have le : A.slice R.light P ⊆ U := (filter_subset _ _).trans parts
    exact ⟨e.grid,btrans e.fit c.sub,le.trans c.labels,fun _ hi => (mem_filter.mp hi).2,
      fun _ hi => c.later (mem_filter.mp hi).1, (card_le_card le).trans_lt c.steps⟩
  · change j+r < j+1+r
    omega
  · intro i hi
    by_cases e : B.tag i = j+1
    · exact .inl (mem_filter.mpr ⟨hi,e⟩)
    have l : i ∈ R.light := mem_filter.mpr ⟨hi,e⟩
    rcases t.cover i l with ⟨P,hp,f⟩|hd|hm
    · exact .inr (.inr (.inr ⟨P,hp,mem_filter.mpr ⟨l,f⟩⟩))
    · exact .inr (.inl hd)
    · obtain ⟨q,hq,hits⟩ := (mem_filter.mp hm).2
      exact .inr (.inr (.inl ⟨q,hq,hits,(vr.light_cap _ l).trans (t.support _ hq).cap.ge⟩))
  · intro x y
    have e : counts T.support x y ≤ A.scale.D := t.depth x y
    change counts T.support x y + limit A.scale j r ≤ limit A.scale (j+1) r
    simp only [limit, Nat.succ_mul]
    omega
  · have bound : A.W (T.drop R) ≤ (4 * (A.scale.D:ℝ) / A.scale.L) * A.W R.light +
        (A.scale.L/A.scale.Γ)*A.W R.heavy := t.direct.trans (add_le_add_right budget _)
    change A.W (T.drop R) + effort A.scale j r * A.W R.light ≤ _
    refine (add_le_add_left bound _).trans ?_
    rw [← balance]
    have free : 0 ≤ ((2 * (r:ℝ) + 4 * A.scale.D * (j+1 : ℝ)) / A.scale.L) * A.W R.heavy :=
      mul_nonneg (div_nonneg (by positivity) h.scales.lp.le)
        (h.profit ((filter_subset _ _).trans pu.sub))
    unfold effort
    push_cast
    simp only [div_eq_mul_inv] at free ⊢
    linarith only [free]
  · have size : (T.support.card : ℝ) ≤ (R.heavy.card:ℝ) * R.L := by
      have e : T.support.card ≤ R.heavy.card * R.D^4 := by
        apply le_trans _ t.size
        unfold Result.size
        omega
      unfold Problem.L
      exact_mod_cast e
    have bound : bill T.support ≤ (A.scale.L/A.scale.Γ)*A.W R.heavy :=
      (sum_by_card (fun q hq => (t.support q hq).cap.le) vr.cap_nonneg size).trans budget
    change bill T.support + expense A.scale r _ (A.W R.light) ≤ _
    rw [← balance]
    unfold expense
    linarith only [bound]
  · exact localBound.pass U pu.sub pu.disjoint c.fit c.pending ne T.terminal pieces t.reserved

end GridMW
