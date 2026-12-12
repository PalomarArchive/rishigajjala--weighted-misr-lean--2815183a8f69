module

public import Global.Choices
public import Global.Basic

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}
variable {f : Menu} {old : Stage}

lemma Legal.raise (l : Legal A B j Q F) : Legal A B (j+1) Q F :=
  ⟨l.toPacking,fun i hi => ⟨(l.tags i hi).1,(l.tags i hi).2.trans (Nat.le_succ _)⟩⟩

/-- The same substitution proves feasibility and exact addition both at
guillotine cuts and when we replace reserved boxes by earlier answers. -/
lemma substitute {ι : Type} {I : Finset ι} {b : ι → Box} {X : ι → IDSet}
    (fit : ∀ x ∈ I, (b x).within Q)
    (apart : ∀ x ∈ I, ∀ y ∈ I, (b x).meets (b y) → x = y)
    (ok : ∀ x ∈ I, Legal A B j (b x) (X x)) :
    Legal A B j Q (I.biUnion X) ∧ A.W (I.biUnion X) = ∑ x ∈ I, A.W (X x) := by
  have same (x) (hx : x ∈ I) (y) (hy : y ∈ I)
      (i) (hi : i ∈ X x) (k) (hk : k ∈ X y) (m : (A.rect i).meets (A.rect k)) :
      x = y := apart _ hx _ hy (meetUp ((ok _ hx).fit _ hi) ((ok _ hy).fit _ hk) m)
  constructor
  · refine ⟨⟨biUnion_subset_iff_forall_subset.mpr (fun _ hx => (ok _ hx).sub),?_,?_⟩,?_⟩
    · intro i hi
      obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp hi
      exact btrans ((ok _ hx).fit _ hi') (fit _ hx)
    · intro i hi k hk m
      obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp hi
      obtain ⟨y,hy,hk'⟩ := mem_biUnion.mp hk
      obtain rfl := same _ hx _ hy _ hi' _ hk' m
      exact (ok _ hx).disjoint _ hi' _ hk' m
    · intro i hi
      obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp hi
      exact (ok _ hx).tags _ hi'
  · apply sum_biUnion
    intro x hx y hy neq
    exact disjoint_left.mpr fun i hi hj => neq (same _ hx _ hy _ hi _ hj (meetSelf _))

def below (A : Board) (Q : Box) (ans : Stage) : Stage :=
  fun P => if _e : A.size P < A.size Q then ans P else ∅

lemma fill_eq (A : Board) (B : Trial) (f : Menu) (j : ℕ) (old : Stage) (Q : Box) :
    fill A B f j old Q =
      A.pick (proposals A B f j old Q (below A Q (fill A B f j old))) := by
  rw [fill]
  rfl

lemma subsize (g : A.grid Q) (m : C ∈ A.splits Q) (p : P ∈ C) : A.size P < A.size Q :=
  child_smaller g ((split_iff.mp m).1.sub _ p)
    (fun e => (split_iff.mp m).2.2.2 (e ▸ p))

lemma members (g : A.grid Q) (m : C ∈ A.splits Q) (ans : Stage) :
    C.biUnion (below A Q ans) = C.biUnion ans := by
  apply biUnion_congr rfl
  intro P hp
  exact dite_eq_left (subsize g m hp)

lemma filled (h : A.Valid) (b : B.Valid A) (fc : MenuCorrect f)
    (hj : j+1 ≤ A.scale.D) (mem : Stored A B j old) :
    Stored A B (j+1) (fill A B f (j+1) old) := by
  intro Q g a
  induction n : A.size Q using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    rw [fill_eq]
    let ans := fill A B f (j+1) old
    let L := proposals A B f (j+1) old Q (below A Q ans)
    have m : (A.pick L) ∈ L := A.pick_mem ⟨old Q,mem_insert_self _ _⟩
    change Legal A B (j+1) Q (A.pick L)
    rcases mem_insert.mp m with eq|e
    · rw [eq]
      exact (mem Q g a).raise
    rcases mem_union.mp e with o|s
    · split at o
      next sm => exact (fc h b (Nat.succ_pos _) hj g a sm mem).legal _ o
      next => simp at o
    · obtain ⟨C,hc,eq⟩ := mem_image.mp s
      rw [← eq,members g hc]
      obtain ⟨pcs,_,cg,_⟩ := split_iff.mp hc
      apply (substitute (b := id) pcs.sub pcs.apart _).1
      intro P hp
      exact ih _ ((subsize g hc hp).trans_eq n) P (cg P hp) (btrans (pcs.sub P hp) a) rfl

lemma matrix_valid (h : A.Valid) (b : B.Valid A) (fc : MenuCorrect f)
    (hj : j ≤ A.scale.D) :
    Stored A B j (matrix A B f j) := by
  induction j with
  | zero =>
    intro Q _ _
    rw [matrix]
    exact ⟨⟨empty_subset _,by simp,by simp [Board.apart]⟩,by simp⟩
  | succ j ih =>
    rw [matrix]
    exact filled h b fc hj (ih ((Nat.le_succ _).trans hj))

lemma chosen (A : Board) (B : Trial) (f : Menu) (j : ℕ) (Q : Box)
    (m : F ∈ proposals A B f (j+1) (matrix A B f j) Q (matrix A B f (j+1)))
    (g : A.grid Q) : A.W F ≤ valuation A B f (j+1) Q := by
  unfold valuation
  rw [matrix,fill_eq]
  apply A.pick_max
  rcases mem_insert.mp m with eq|z
  · exact mem_insert.mpr (.inl eq)
  apply mem_insert_of_mem
  rcases mem_union.mp z with a|s
  · exact mem_union_left _ a
  · obtain ⟨C,hc,eq⟩ := mem_image.mp s
    exact mem_union_right _ (mem_image.mpr ⟨C,hc,(members g hc _).trans eq⟩)

lemma bellman (h : A.Valid) (b : B.Valid A) (fc : MenuCorrect f) :
    Bellman A B (valuation A B f) := by
  constructor
  · intro j hj Q g a
    exact h.profit (matrix_valid h b fc hj Q g a).sub
  · rintro (_|j) pj _ Q g _
    · omega
    exact chosen _ _ _ _ _ (mem_insert_self _ _) g
  · rintro (_|j) pj hj Q g a C pcs cnt cg
    · omega
    by_cases m : Q ∈ C
    · have e : C = {Q} := by
        ext P
        rw [mem_singleton]
        exact ⟨fun hp => pcs.apart P hp Q m (meetUp (brefl _) (pcs.sub _ hp) (meetSelf _)),
          fun he => he.symm ▸ m⟩
      rw [e,sum_singleton]
    have sub := substitute (b := id) pcs.sub pcs.apart
      (fun P hp => matrix_valid h b fc hj P (cg P hp) (btrans (pcs.sub P hp) a))
    apply le_trans sub.2.ge
    apply chosen _ _ _ _ _ _ g
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
      ⟨C,split_iff.mpr ⟨pcs,cnt,cg,m⟩,rfl⟩))
  · rintro (_|j) pj hj Q g a sm
    · omega
    have old := matrix_valid h b fc ((Nat.le_succ j).trans hj)
    obtain ⟨Z,z,ok⟩ := (fc h b pj hj g a sm old).choice
    refine ⟨Z,z,⟨?_⟩⟩
    intro F sub pf inside stages live C pcs test
    obtain ⟨I,m,le⟩ := ok F sub pf inside stages live C pcs test
    apply le.trans
    apply chosen _ _ _ _ _ _ g
    exact mem_insert_of_mem (mem_union_left _ ((ite_eq_left sm).symm ▸ m))

end GridMW
