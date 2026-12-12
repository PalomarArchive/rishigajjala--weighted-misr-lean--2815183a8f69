module

public import Bands.Potential

@[expose] public section

/-! Certificates and elementary operations for recursive partitions. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {B : Problem} {P Q : Box} {R : Result} {t d m t' d' m' : ℕ}
  {goal goal' : ℕ → Prop}

def Result.covers (R : Result) (B : Problem) (i : ℕ) : Prop :=
  (∃ E ∈ R.terminal, (B.rect i).within E) ∨
  (∃ E ∈ R.omitted, (B.rect i).within E) ∨
  (∃ T ∈ R.tests, T.hits B i) ∨
  (∃ S ∈ R.support, S.marks (B.rect i))

lemma Result.covers_mono {S : Result} {i : ℕ}
    (a : R.terminal ⊆ S.terminal) (b : R.omitted ⊆ S.omitted)
    (c : R.tests ⊆ S.tests) (d : R.support ⊆ S.support)
    (hi : R.covers B i) : S.covers B i := by
  rcases hi with ⟨E,h,h'⟩ | ⟨E,h,h'⟩ | ⟨T,h,h'⟩ | ⟨U,h,h'⟩
  · exact .inl ⟨E,a h,h'⟩
  · exact .inr (.inl ⟨E,b h,h'⟩)
  · exact .inr (.inr (.inl ⟨T,c h,h'⟩))
  · exact .inr (.inr (.inr ⟨U,d h,h'⟩))

structure Local (B : Problem) (P : Box) (R : Result) : Prop where
  term : ∀ E ∈ R.terminal, E.within P ∧ Reserved B E
  apart : ∀ E ∈ R.terminal, ∀ U ∈ R.terminal, E.meets U → E = U
  omitted : ∀ E ∈ R.omitted, E.within P ∧ (¬Stab B.ax E.X ∨ ¬Stab B.ay E.Y)
  tests : ∀ T ∈ R.tests, T.box.within P ∧ Cheap B T
  support : ∀ S ∈ R.support, S.box.within P ∧ Costly B S

structure Budget (R : Result) (t d m : ℕ) : Prop where
  size : R.size ≤ m
  tests : ∀ i, (R.tests.filter (fun T => i ∈ T.members)).card ≤ t
  depth : ∀ x y, (R.support.filter (fun S => S.box.hit x y)).card ≤ d

/-- A partial plan only needs to cover labels satisfying its goal. -/
def Plan (B : Problem) (P : Box) (goal : ℕ → Prop) (t d m : ℕ) : Prop :=
  ∃ R : Result, Local B P R ∧ Budget R t d m ∧ ∀ i, goal i → R.covers B i

abbrev Makes (B : Problem) (P : Box) (t d m : ℕ) :=
  Plan B P (fun i => i ∈ live B P) t d m

abbrev Built (B : Problem) (P : Box) (t : ℕ) :=
  Makes B P t (B.rank P.Y) (charge B t P)

lemma Plan.weaken (p : Plan B P goal t d m) (ht : t ≤ t') (hd : d ≤ d')
    (hm : m ≤ m') : Plan B P goal t' d' m' := by
  obtain ⟨r,a,b,c⟩ := p
  exact ⟨r,a,⟨b.size.trans hm,fun i => (b.tests i).trans ht,
    fun x y => (b.depth x y).trans hd⟩,c⟩

lemma Plan.pre (p : Plan B P goal t d m) (h : ∀ i, goal' i → goal i) :
    Plan B P goal' t d m := by
  obtain ⟨r,a,b,c⟩ := p
  exact ⟨r,a,b,fun i hi => c i (h i hi)⟩

lemma emptyPlan (none : ¬(live B P).Nonempty) (t d m : ℕ) : Makes B P t d m := by
  refine ⟨⟨∅,∅,∅,∅⟩,?_,?_,fun i hi => (none ⟨i,hi⟩).elim⟩
  · constructor <;> simp
  · constructor <;> simp [Result.size]

lemma omittedPlan (s : ¬ Stab B.ax P.X ∨ ¬ Stab B.ay P.Y) (t d : ℕ)
    (cost : 1 ≤ m) : Makes B P t d m := by
  refine ⟨⟨∅,{P},∅,∅⟩,?_,?_,?_⟩
  · refine ⟨by simp,by simp,?_,by simp,by simp⟩
    intro E hE
    obtain rfl := mem_singleton.mp hE
    exact ⟨brefl _,s⟩
  · constructor <;> simp [Result.size,cost]
  · intro i hi
    exact .inr (.inl ⟨P,mem_singleton_self _,(mem_live.mp hi).2⟩)

lemma reservePlan (r : Reserved B P) (t : ℕ) : Built B P t := by
  refine ⟨⟨{P},∅,∅,∅⟩,?_,?_,?_⟩
  · refine ⟨?_,by simp,by simp,by simp,by simp⟩
    intro E hE
    obtain rfl := mem_singleton.mp hE
    exact ⟨brefl _,r⟩
  · constructor <;> simp [Result.size,charge_pos]
  · intro i hi
    exact .inl ⟨P,mem_singleton_self _,(mem_live.mp hi).2⟩

lemma filtered_insert {α : Type} [DecidableEq α] (a : α) (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    ((insert a s).filter p).card ≤ (s.filter p).card + 1 := by
  apply le_trans _ (card_insert_le a (s.filter p))
  apply card_le_card
  intro x hx
  obtain ⟨h,b⟩ := mem_filter.mp hx
  rcases mem_insert.mp h with rfl | m
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_filter.mpr ⟨m,b⟩)

lemma Plan.check (plan : Plan B P goal t d m) (T : Test)
    (ok : Cheap B T) (sub : T.box.within P)
    (route : ∀ i, goal' i → T.hits B i ∨ goal i) :
    Plan B P goal' (t+1) d m := by
  obtain ⟨r,loc,bud,go⟩ := plan
  refine ⟨{r with tests := insert T r.tests},?_,?_,?_⟩
  · refine ⟨loc.term,loc.apart,loc.omitted,?_,loc.support⟩
    intro A hA
    rcases mem_insert.mp hA with rfl | h
    · exact ⟨sub,ok⟩
    · exact loc.tests A h
  · exact ⟨bud.size,fun i =>
      (filtered_insert T r.tests (fun U => i ∈ U.members)).trans
        (Nat.succ_le_succ (bud.tests i)),bud.depth⟩
  · intro i hi
    rcases route i hi with a | b
    · exact .inr (.inr (.inl ⟨T,mem_insert_self _ _,a⟩))
    · exact Result.covers_mono (R := r) (Subset.refl _) (Subset.refl _) (subset_insert _ _)
        (Subset.refl _) (go i b)

lemma Plan.cut (plan : Plan B P goal t d m) (S : HSupport)
    (ok : Costly B S) (sub : S.box.within P)
    (route : ∀ i, goal' i → S.marks (B.rect i) ∨ goal i) :
    Plan B P goal' t (d+1) (m+1) := by
  obtain ⟨r,loc,bud,go⟩ := plan
  refine ⟨{r with support := insert S r.support},?_,?_,?_⟩
  · refine ⟨loc.term,loc.apart,loc.omitted,loc.tests,?_⟩
    intro A hA
    rcases mem_insert.mp hA with rfl | h
    · exact ⟨sub,ok⟩
    · exact loc.support A h
  · refine ⟨?_,bud.tests,fun x y =>
      (filtered_insert S r.support (fun U => U.box.hit x y)).trans
        (Nat.succ_le_succ (bud.depth x y))⟩
    have h := bud.size
    have h' := card_insert_le S r.support
    change r.terminal.card + r.omitted.card + (insert S r.support).card ≤ m + 1
    unfold Result.size at h
    omega
  · intro i hi
    rcases route i hi with a | b
    · exact .inr (.inr (.inr ⟨S,mem_insert_self _ _,a⟩))
    · exact Result.covers_mono (R := r) (Subset.refl _) (Subset.refl _) (Subset.refl _)
        (subset_insert _ _) (go i b)

end Bands
