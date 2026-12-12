module

public import Global.Move

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}
variable {M : Move} {T : Box → Trace}

def Move.attach (M : Move) (T : Box → Trace) : Trace :=
  ⟨M.keep ∪ M.children.biUnion (fun P => (T P).keep),
   M.loss ∪ M.children.biUnion (fun P => (T P).loss),
   M.marks ∪ M.children.biUnion (fun P => (T P).marks)⟩

def Branches (A : Board) (B : Trial) (F : IDSet) (v : Value)
    (M : Move) (T : Box → Trace) :=
  ∀ P ∈ M.children, Score A B F v M.stage M.turns P (A.slice M.pending P) (T P)

lemma Step.covered (s : Step A B F v j r Q U M) (d : Branches A B F v M T)
    (hi : i ∈ U) :
    i ∈ (M.attach T).keep ∨ i ∈ (M.attach T).loss ∨
      Mark (M.attach T).marks (A.rect i) (A.w i) := by
  rcases s.cover i hi with k|l|⟨q,hq,ok⟩|⟨P,hp,mi⟩
  · exact .inl (mem_union_left _ k)
  · exact .inr (.inl (mem_union_left _ l))
  · exact .inr (.inr ⟨q,mem_union_left _ hq,ok⟩)
  · rcases (d _ hp).cover i mi with k|l|⟨q,hq,ok⟩
    · exact .inl (mem_union_right _ (mem_biUnion.mpr ⟨P,hp,k⟩))
    · exact .inr (.inl (mem_union_right _ (mem_biUnion.mpr ⟨P,hp,l⟩)))
    · exact .inr (.inr ⟨q,mem_union_right _ (mem_biUnion.mpr ⟨P,hp,hq⟩),ok⟩)

lemma Step.depth_bound (s : Step A B F v j r Q U M) (d : Branches A B F v M T)
    (x y : ℝ) : counts (M.attach T).marks x y ≤ limit A.scale j r := by
  apply le_trans _ (s.depth x y)
  unfold counts Move.attach
  rw [filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  by_cases occ : ∃ P ∈ M.children, P.hit x y
  · obtain ⟨P,hp,pt⟩ := occ
    refine le_trans ?_ ((d P hp).depth x y)
    apply card_le_card
    intro q hq
    obtain ⟨m,u⟩ := mem_filter.mp hq
    obtain ⟨R,hr,mq⟩ := mem_biUnion.mp m
    have eq := s.pieces.apart P hp R hr ⟨x,y,pt,bhup ((d R hr).geometry q mq).2 u⟩
    subst R
    exact mem_filter.mpr ⟨mq,u⟩
  · apply le_trans _ (Nat.zero_le _)
    rw [Nat.le_zero,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨m,u⟩ := mem_filter.mp hq
    obtain ⟨R,hr,mq⟩ := mem_biUnion.mp m
    exact occ ⟨R,hr,bhup ((d R hr).geometry q mq).2 u⟩

lemma glue_weight {S : IDSet} {W : Box → IDSet}
    (h : A.Valid) (sub : S ⊆ A.labels) (subs : ∀ P ∈ C, W P ⊆ A.labels) :
    A.W (S ∪ C.biUnion W) ≤ A.W S + ∑ P ∈ C, A.W (W P) :=
  (sum_union_le_total (h.nn sub)).trans
    (add_le_add_right (union_le_total fun _ hm => h.nn (subs _ hm)) _)

lemma Step.sum_expense (s : Step A B F v j r Q U M) (h : A.Valid) (sub : U ⊆ A.labels) :
    ∑ P ∈ M.children, expense A.scale M.turns (A.cloud.mass P) (A.W (A.slice M.pending P))
      ≤ expense A.scale M.turns (A.cloud.mass Q) (A.W M.pending) := by
  simp only [expense,sum_add_distrib,← mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h.pieces s.pieces) (div_nonneg (by positivity) h.scales.gp.le))
    (mul_le_mul_of_nonneg_left (h.slices (s.pending.trans sub) s.pieces)
      (div_nonneg h.scales.lp.le h.scales.gp.le))

lemma Step.charge (s : Step A B F v j r Q U M)
    (d : Branches A B F v M T) (h : A.Valid) (sub : U ⊆ A.labels) :
    bill (M.attach T).marks ≤ expense A.scale r (A.cloud.mass Q) (A.W U) := by
  let H : Box → Finset HSupport := fun P => (T P).marks
  have nn : ∀ q ∈ M.marks, 0 ≤ q.cap := fun q hq => (s.geometry _ hq).1.nonneg
  have np : ∀ P ∈ M.children, ∀ q ∈ H P, 0 ≤ q.cap :=
    fun P hp q hq => ((d P hp).geometry q hq).1.nonneg
  apply le_trans _ s.cap
  refine (sum_union_le_total (f := HSupport.cap) nn).trans (add_le_add_right ?_ _)
  refine (union_le_total (f := HSupport.cap) (T := H) np).trans ?_
  exact (sum_le_sum fun P hp => (d P hp).cap).trans (s.sum_expense h sub)

lemma Step.join (s : Step A B F v j r Q U M)
    (d : Branches A B F v M T) (h : A.Valid) (sub : U ⊆ A.labels) :
    Score A B F v j r Q U (M.attach T) := by
  have sl (P) : A.slice M.pending P ⊆ U := (filter_subset _ _).trans s.pending
  have sk (P) (hp : P ∈ M.children) := (d P hp).kept.trans (sl P)
  have sd (P) (hp : P ∈ M.children) := (d P hp).lost.trans (sl P)
  constructor
  · apply union_subset s.kept
    intro i hi
    obtain ⟨P,hp,k⟩ := mem_biUnion.mp hi
    exact sk P hp k
  · apply union_subset s.lost
    intro i hi
    obtain ⟨P,hp,k⟩ := mem_biUnion.mp hi
    exact sd P hp k
  · exact fun _ hi => s.covered d hi
  · intro q hq
    rcases mem_union.mp hq with m|t
    · exact s.geometry q m
    obtain ⟨P,hp,mm⟩ := mem_biUnion.mp t
    obtain ⟨pp,f⟩ := (d P hp).geometry q mm
    exact ⟨pp,btrans f (s.pieces.sub _ hp)⟩
  · exact s.depth_bound d
  · apply le_trans _ s.direct
    refine (glue_weight (W := fun P => (T P).loss) h (s.lost.trans sub)
      (fun P hp => (sd P hp).trans sub)).trans (add_le_add_right ?_ _)
    refine (sum_le_sum fun P hp => (d P hp).direct).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.slices (s.pending.trans sub) s.pieces) (effort_nn h _ _)
  · exact s.charge d h sub
  · apply le_trans _ s.value
    refine (mul_le_mul_of_nonneg_left
      (glue_weight (W := fun P => (T P).keep) h (s.kept.trans sub)
        (fun P hp => (sk P hp).trans sub)) h.scales.keep).trans ?_
    rw [mul_add,mul_sum]
    exact add_le_add_right (sum_le_sum fun P hp => (d P hp).value) _

end GridMW
