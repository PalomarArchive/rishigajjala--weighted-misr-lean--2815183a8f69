module

public import Bands.Plans

@[expose] public section

/-! Combining recursive calls in disjoint boxes. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {B : Problem} {P : Box} {C : Finset Box} {t d : ℕ}

/-- The child goal for a subdivision. -/
def delegated (B : Problem) (C : Finset Box) (i : ℕ) :=
  ∃ Q ∈ C, i ∈ live B Q

def combined (C : Finset Box) (q : Box → Result) : Result where
  terminal := C.biUnion fun Q => (q Q).terminal
  omitted := C.biUnion fun Q => (q Q).omitted
  tests := C.biUnion fun Q => (q Q).tests
  support := C.biUnion fun Q => (q Q).support

lemma combined.covers {Q : Box} {q : Box → Result} {i : ℕ}
    (hQ : Q ∈ C) (ok : (q Q).covers B i) : (combined C q).covers B i := by
  exact Result.covers_mono (R := q Q)
    (fun _ e => mem_biUnion.mpr ⟨Q,hQ,e⟩)
    (fun _ e => mem_biUnion.mpr ⟨Q,hQ,e⟩)
    (fun _ e => mem_biUnion.mpr ⟨Q,hQ,e⟩)
    (fun _ e => mem_biUnion.mpr ⟨Q,hQ,e⟩) ok

lemma combined.local_ok (pcs : Pieces P C) {q : Box → Result}
    (ok : ∀ Q ∈ C, Local B Q (q Q)) : Local B P (combined C q) := by
  constructor
  · intro E hE
    obtain ⟨Q,hQ,he⟩ := mem_biUnion.mp hE
    obtain ⟨m,s⟩ := (ok Q hQ).term E he
    exact ⟨btrans m (pcs.sub Q hQ),s⟩
  · intro E hE V hV meet
    obtain ⟨Q,hQ,he⟩ := mem_biUnion.mp hE
    obtain ⟨U,hU,hv⟩ := mem_biUnion.mp hV
    have e := pcs.apart Q hQ U hU (meetUp ((ok Q hQ).term E he).1
      ((ok U hU).term V hv).1 meet)
    subst U
    exact (ok Q hQ).apart E he V hv meet
  · intro E hE
    obtain ⟨Q,hQ,he⟩ := mem_biUnion.mp hE
    obtain ⟨m,s⟩ := (ok Q hQ).omitted E he
    exact ⟨btrans m (pcs.sub Q hQ),s⟩
  · intro T hT
    obtain ⟨Q,hQ,ht⟩ := mem_biUnion.mp hT
    obtain ⟨m,s⟩ := (ok Q hQ).tests T ht
    exact ⟨btrans m (pcs.sub Q hQ),s⟩
  · intro S hS
    obtain ⟨Q,hQ,hs⟩ := mem_biUnion.mp hS
    obtain ⟨m,s⟩ := (ok Q hQ).support S hs
    exact ⟨btrans m (pcs.sub Q hQ),s⟩

lemma combined.size (C : Finset Box) (q : Box → Result) :
    (combined C q).size ≤ ∑ Q ∈ C, (q Q).size := by
  unfold Result.size combined
  simp only [sum_add_distrib]
  exact add_le_add (add_le_add card_biUnion_le card_biUnion_le) card_biUnion_le

/-- An event involving a particular label or point can occur only in
the unique child containing it. -/
lemma one_child {α : Type} [DecidableEq α] (f : Box → Finset α)
    (keep : α → Prop) [DecidablePred keep] (n : ℕ)
    (bound : ∀ Q ∈ C, ((f Q).filter keep).card ≤ n)
    (unique : ∀ Q ∈ C, ∀ U ∈ C, ∀ a ∈ f Q, ∀ b ∈ f U,
      keep a → keep b → Q = U) :
    ((C.biUnion f).filter keep).card ≤ n := by
  by_cases hs : ((C.biUnion f).filter keep).Nonempty
  · obtain ⟨a,ma⟩ := hs
    obtain ⟨ju,ka⟩ := mem_filter.mp ma
    obtain ⟨Q,hQ,hq⟩ := mem_biUnion.mp ju
    refine le_trans (card_le_card ?_) (bound Q hQ)
    intro b mb
    obtain ⟨jv,kb⟩ := mem_filter.mp mb
    obtain ⟨U,hU,hu⟩ := mem_biUnion.mp jv
    obtain rfl := unique Q hQ U hU a hq b hu ka kb
    exact mem_filter.mpr ⟨hu,kb⟩
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    exact Nat.zero_le _

lemma combined.budget (pcs : Pieces P C) {q : Box → Result} {m : Box → ℕ}
    (ok : ∀ Q ∈ C, Local B Q (q Q))
    (bud : ∀ Q ∈ C, Budget (q Q) t d (m Q)) :
    Budget (combined C q) t d (∑ Q ∈ C, m Q) := by
  refine ⟨(combined.size C q).trans (sum_le_sum (fun Q hQ => (bud Q hQ).size)),?_,?_⟩
  · intro i
    refine one_child (C := C) (fun Q => (q Q).tests) (fun T => i ∈ T.members) t
      (fun Q hQ => (bud Q hQ).tests i) ?_
    intro Q hQ U hU a ha b hb ma mb
    obtain ⟨suba,ca⟩ := (ok Q hQ).tests a ha
    obtain ⟨subb,cb⟩ := (ok U hU).tests b hb
    exact pcs.apart Q hQ U hU (meetUp (btrans (ca.inside i ma) suba)
      (btrans (cb.inside i mb) subb) (meetSelf _))
  · intro x y
    refine one_child (C := C) (fun Q => (q Q).support) (fun S => S.box.hit x y) d
      (fun Q hQ => (bud Q hQ).depth x y) ?_
    intro Q hQ U hU a ha b hb ma mb
    exact pcs.apart Q hQ U hU
      ⟨x,y,bhup ((ok Q hQ).support a ha).1 ma,bhup ((ok U hU).support b hb).1 mb⟩

lemma combine (pcs : Pieces P C) (m : Box → ℕ)
    (plans : ∀ Q ∈ C, Makes B Q t d (m Q)) :
    Plan B P (delegated B C) t d (∑ Q ∈ C, m Q) := by
  let q : Box → Result := fun Q =>
    if hQ : Q ∈ C then Classical.choose (plans Q hQ) else ⟨∅,∅,∅,∅⟩
  have hq (Q) (hQ : Q ∈ C) :
      Local B Q (q Q) ∧ Budget (q Q) t d (m Q) ∧
        ∀ i ∈ live B Q, (q Q).covers B i := by
    dsimp only [q]
    rw [dite_eq_left hQ]
    exact Classical.choose_spec (plans Q hQ)
  have valid (Q) (hQ : Q ∈ C) := (hq Q hQ).1
  refine ⟨combined C q, combined.local_ok pcs valid,
    combined.budget pcs valid (fun Q hQ => (hq Q hQ).2.1),?_⟩
  intro i h
  obtain ⟨Q,hQ,hi⟩ := h
  exact combined.covers hQ ((hq Q hQ).2.2 i hi)

end Bands
