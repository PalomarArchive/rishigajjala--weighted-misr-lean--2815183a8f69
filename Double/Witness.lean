module

public import Double.Greedy

@[expose] public section

/-! A crossing missed in both counts forces an intersection in the packing. -/
noncomputable section
open Classical Finset
namespace CutCount

variable {S : Scene} {A B : Side} {i : ℕ} {L : ℝ}

def atGap (S : Scene) (A : Side) (i : ℕ) : Prop :=
  flagged S (A.owner i) (S.x i)

def atBoundary (S : Scene) (A B : Side) (i : ℕ) : Prop :=
  ∃ z ∈ ends S (A.owner i), (B.owner i).box.hit (S.y i) z

lemma event_in (pk : Packing S) (a : Ready L S A) (hi : i ∈ S.events) :
    (A.owner i).box.hit (S.x i) (S.y i) :=
  Box.pass (a.event_fit i hi) (pk.point i hi)

lemma cross_witness (pk : Packing S) (a : Ready L S A) (b : Ready L S.turn B)
    (hi : i ∈ S.events)
    (clear : ¬ atGap S A i) (avoid : ¬ atBoundary S A B i) :
    ∃ k ∈ S.family, (∃ y, (S.rect k).Y.hit y ∧ (A.owner i).box.Y.hit y) ∧
      (S.rect k).X.spans (B.owner i).box.Y := by
  have hp := a.tested _ (a.valid i hi)
  have C := certified pk hp
  have pt := event_in pk a hi
  have qt := event_in pk.turn b hi
  obtain ⟨k,hk,_,reach⟩ := C.cover _ pt.1 (fun g gm gx => clear ⟨g,gm,gx⟩)
  refine ⟨k,hp.list_sub (C.members hk),hp.overlap _ (C.members hk),reach _ qt.2 ?_⟩
  intro g hg endHere
  apply avoid
  rcases endHere with l|r
  · exact ⟨g.lo,mem_union.mpr (.inl (mem_image_of_mem _ hg)), qt.1, l⟩
  · exact ⟨g.hi,mem_union.mpr (.inr (mem_image_of_mem _ hg)), qt.1, r⟩

lemma no_cross (pk : Packing S) (a : Ready L S A) (b : Ready L S.turn B)
    (hi : i ∈ S.events)
    (ca : ¬ atGap S A i) (cb : ¬ atGap S.turn B i)
    (ea : ¬ atBoundary S A B i) (eb : ¬ atBoundary S.turn B A i) : False := by
  obtain ⟨k,hk,⟨y,yk,yp⟩,spanK⟩ := cross_witness pk a b hi ca ea
  obtain ⟨j,hj,⟨x,xj,xq⟩,spanJ⟩ := cross_witness pk.turn b a hi cb eb
  have xk := Span.pass (Span.spanned spanK) xq
  have yj := Span.pass (Span.spanned spanJ) yp
  have e := pk.unique k hk j hj x y ⟨xk,yk⟩ ⟨xj,yj⟩
  subst j
  have ex := Span.pass (Span.spanned spanK) (event_in pk.turn b hi).2
  have ey := Span.pass (Span.spanned spanJ) (event_in pk a hi).2
  have ee := pk.unique k hk i (pk.sub hi) _ _ ⟨ex,ey⟩ (pk.point i hi)
  subst k
  exact not_lt.mpr (b.event_fit i hi).2.1 spanK.1

end CutCount
