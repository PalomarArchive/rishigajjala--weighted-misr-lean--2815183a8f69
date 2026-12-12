module

public import Audit.Color

@[expose] public section

/-! Relabel each lower-bound example by the integers from 0 through
n - 1. Any labelled boundary slicing then gives a slicing in the
geometric construction. The direction matters for the lower bound. -/

noncomputable section
namespace Article
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false
open Guillotine (Rect Sep)
open Guillotine.GridDP (proj)

variable {F : Family} {f : ℕ → Rect} {S : Finset Rect} {A : Labels}

def copyBox (a : Rect) : Rectangle := ⟨a.x.l,a.x.r,a.y.l,a.y.r,a.x.pos.le,a.y.pos.le⟩

structure Copy (S : Finset Rect) (F : Family) (f : ℕ → Rect) : Prop where
  onto : F.ids.image f = S
  inj : Set.InjOn f ↑F.ids
  same : ∀ i ∈ F.ids, F.box i = copyBox (f i)

lemma relabel (S : Finset Rect) : ∃ F f, Copy S F f := by
  let e : Fin S.card ≃ ↥S := (equivFinOfCardEq (s := S) rfl).symm
  let fallback : Rect := ⟨⟨0,1,zero_lt_one⟩,⟨0,1,zero_lt_one⟩⟩
  let f := fun i : ℕ => if h : i < S.card then (e ⟨i,h⟩).val else fallback
  let F : Family := ⟨range S.card,fun i _ => copyBox (f i)⟩
  have eq : F.ids.image f = S := by
    ext a
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      have h : i < S.card := mem_range.mp hi
      simp only [f,dite_eq_left h]
      exact (e ⟨i,h⟩).property
    · intro m
      obtain ⟨i,hi⟩ := e.surjective ⟨a,m⟩
      refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
      simp only [f,dite_eq_left i.isLt,Fin.eta,hi]
  refine ⟨F,f,eq,card_image_iff.mp ?_,?_⟩
  · rw [eq]
    exact (card_range S.card).symm
  · intro i hi
    simp only [Family.box,dite_eq_left hi]
    rfl

lemma Copy.valid (a : Copy S F f) : Valid interior F := by
  intro _ i hi
  rw [a.same i hi]
  exact ⟨(f i).x.pos,(f i).y.pos⟩

lemma Copy.full (a : Copy S F f) (p : Guillotine.ClosedPacking S) (c : Convention) :
    Packing c F F.ids := by
  refine ⟨Subset.rfl,?_⟩
  intro i hi j hj ne
  have h : f i ∈ S := a.onto ▸ mem_image_of_mem f hi
  have k : f j ∈ S := a.onto ▸ mem_image_of_mem f hj
  have sep := p _ h _ k (fun z => ne (a.inj hi hj z))
  rw [a.same i hi,a.same j hj]
  cases c with
  | closed =>
    rcases sep with e|e|e|e
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  | interior => exact p.packing _ h _ k (fun z => ne (a.inj hi hj z))

lemma Copy.geom (a : Copy S F f) (m : A ⊆ F.ids) (t : Slices boundary F A) :
    Sep (A.image f) := by
  induction t with
  | leaf h => exact .leaf (card_image_le.trans h)
  | @cut U V d u _ _ cond _ _ l r =>
    have sub : U ⊆ F.ids := subset_union_left.trans m
    have sub' : V ⊆ F.ids := subset_union_right.trans m
    obtain ⟨i,hi,g⟩ := exists_max_image U (fun i => (proj d (f i)).r) u
    have line : Guillotine.SplitAt (proj d) (proj d (f i)).r (U.image f) (V.image f) := by
      constructor
      · intro A h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact g j hj
      · intro A h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        have cut := cond i hi j hj
        rw [a.same i (sub hi),a.same j (sub' hj)] at cut
        cases d <;> exact cut
    rw [image_union]
    cases d
    · exact .horizontal _ line (l sub) (r sub')
    · exact .vertical _ line (l sub) (r sub')

lemma Copy.cover (a : Copy S F f) {k : ℕ} (h : Partition F k) :
    Guillotine.Colorable k S := by
  obtain ⟨paint,t⟩ := h
  refine ⟨fun i => (F.ids.filter fun j => paint j = i).image f,?_,?_⟩
  · intro i
    exact ⟨(image_subset_image (filter_subset _ _)).trans a.onto.subset,
      a.geom (filter_subset _ _) (t i)⟩
  · intro x z
    rw [← a.onto] at z
    obtain ⟨j,hj,rfl⟩ := mem_image.mp z
    exact ⟨paint j,mem_image_of_mem _ (mem_filter.mpr ⟨hj,rfl⟩)⟩

lemma all_opt {c : Convention} (p : Packing c F F.ids) : OPT c F (ones F) = F.ids.card := by
  obtain ⟨U,q,e⟩ := attain_opt c F (ones F)
  refine le_antisymm ?_ ?_
  · rw [e,ones_count q.1]
    exact Nat.cast_le.mpr (card_le_card q.1)
  · exact (ones_count (F := F) Subset.rfl).symm.trans_le (le_opt p _)

lemma has_unit {c : Convention} {r : Rule} (ne : F.ids.Nonempty) :
    0 < OPTg c r F (ones F) := by
  obtain ⟨i,hi⟩ := ne
  have p : Packing c F {i} := ⟨singleton_subset_iff.mpr hi,by simp⟩
  have h := le_optg (r := r) p (Slices.leaf (by simp)) (ones F)
  rw [ones_count p.1,card_singleton,Nat.cast_one] at h
  exact zero_lt_one.trans_le h

lemma sharp (n : ℕ) (hn : 0 < n) :
    ∃ F : Family, F.ids.card = n ∧ Valid interior F ∧ Packing closed F F.ids ∧
      (∀ c, OPT c F (ones F) = ↑n ∧ 0 < OPTg c boundary F (ones F) ∧
        ((1 + Guillotine.logStar n : ℕ) : ℝ) / 16 ≤ OPT c F (ones F) / OPTg c boundary F (ones F)) ∧
      ∀ k, Partition F k → 1 + Guillotine.logStar n ≤ 16 * k := by
  obtain ⟨t,S,h,_,p,_,size,small,_,colors⟩ := Guillotine.strictOptimalLoss n hn
  obtain ⟨F,f,a⟩ := relabel S
  have card := (card_image_of_injOn a.inj).symm.trans ((congrArg card a.onto).trans size)
  have ne := card_pos.mp (card.symm ▸ hn : 0 < F.ids.card)
  rw [h.eq, Nat.add_comm] at colors small
  refine ⟨F,card,a.valid,a.full p closed,?_,fun k g => colors k (a.cover g)⟩
  intro c
  have e := (all_opt (a.full p c)).trans (congrArg Nat.cast card)
  have pos : 0 < OPTg c boundary F (ones F) := has_unit ne
  refine ⟨e,pos,?_⟩
  obtain ⟨A,q,l,val⟩ := attain_optg c boundary F (ones F)
  have sub := (image_subset_image (f := f) q.1).trans a.onto.subset
  have b := small _ sub (a.geom q.1 l)
  have inj : Set.InjOn f ↑A := a.inj.mono (fun _ m => q.1 m)
  rw [card_image_of_injOn inj] at b
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 16) pos).mpr
  rw [val,ones_count q.1,e,mul_comm (n : ℝ)]
  exact_mod_cast b

theorem theorem2 : Theorem2 Guillotine.logStar := by
  obtain ⟨D,paint⟩ := colors
  obtain ⟨C,h,b⟩ := upper _ rfl
  refine ⟨threshold,⟨max D C,h.trans_le (le_max_right _ _),
    paint _ (le_max_left _ _),?_⟩,sharp⟩
  intro c F v w hw
  obtain ⟨g,t⟩ := b _ _ v w hw
  have mono (k : ℕ) : (↑(C*(1+k)) : ℝ) ≤ ↑(max D C*(1+k)) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_right _ _))
  have nn : 0 ≤ OPTg c boundary F w := by
    have e := le_optg (r := boundary) (empty_pack c F) (Slices.leaf (by simp)) w
    simpa [weight] using e
  refine ⟨fun A q => (g _ q).trans (mul_le_mul_of_nonneg_right (mono _) nn),?_⟩
  intro pos
  exact ⟨(t pos).1,(t pos).2.trans (mono _)⟩

end Article
