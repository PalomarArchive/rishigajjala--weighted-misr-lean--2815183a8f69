module

public import Guillotine.High
public import Guillotine.Forests
public import Guillotine.FinishRow
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

/-! Combining colors does not require a common cutting tree.
Rows are partitioned independently in each subtree and equal row
indices are reunited across the children. -/
variable {S T U A B C : Finset Rect} {k m n : ℕ}

lemma Rows.enlarge (r : Rows k S) (h : k ≤ n) : Rows n S := by
  induction r with
  | node v sm w _ ih => exact Rows.node v (sm.trans h) w ih

lemma local_strip (A : Finset Rect) (sm : A.card ≤ k+1) :
    ∃ B ⊆ A, B.card ≤ k ∧ ∃ C ⊆ A, C.card ≤ 1 ∧ ∀ a ∈ A, a ∈ B ∨ a ∈ C := by
  rcases A.eq_empty_or_nonempty with e|⟨a,m⟩
  · exact ⟨∅,empty_subset _,card_empty.le.trans (Nat.zero_le _),∅,empty_subset _,
      by simp,by simp [e]⟩
  refine ⟨A.erase a,erase_subset _ _,by have := card_erase_add_one m; omega,
    {a},singleton_subset_iff.mpr m,by simp,?_⟩
  intro b mb
  by_cases e : b = a
  · exact .inr (mem_singleton.mpr e)
  · exact .inl (mem_erase.mpr ⟨e,mb⟩)

lemma Rows.strip (r : Rows (k+1) S) :
    ∃ T ⊆ S, Rows k T ∧ ∃ U ⊆ S, Rows 1 U ∧ ∀ a ∈ S, a ∈ T ∨ a ∈ U := by
  induction r with
  | @node A C F v sm w _ ih =>
    obtain ⟨B,b,hb,D,d,hd,cover⟩ := local_strip A sm
    choose! G g kg H h kh both using ih
    have u : C.biUnion G ⊆ C.biUnion F :=
      biUnion_subset.mpr fun q m => Subset.trans (g q m) (subset_biUnion_of_mem F m)
    have j : C.biUnion H ⊆ C.biUnion F :=
      biUnion_subset.mpr fun q m => Subset.trans (h q m) (subset_biUnion_of_mem F m)
    refine ⟨B ∪ C.biUnion G,union_subset_union b u,
      Rows.node (v.sub b) hb (F := G) (fun q m a e => w q m a (g q m e)) kg,
      D ∪ C.biUnion H,union_subset_union d j,
      Rows.node (v.sub d) hd (F := H) (fun q m a e => w q m a (h q m e)) kh,?_⟩
    intro a ma
    rcases mem_union.mp ma with t|t
    · exact (cover a t).imp (mem_union_left _) (mem_union_left _)
    obtain ⟨q,m,t⟩ := mem_biUnion.mp t
    exact (both q m a t).imp (fun z => mem_union_right _ (mem_biUnion.mpr ⟨q,m,z⟩))
      (fun z => mem_union_right _ (mem_biUnion.mpr ⟨q,m,z⟩))

lemma Colorable.raise (h : Colorable k S) (le : k ≤ n) : Colorable n S := by
  obtain ⟨f,g,cover⟩ := h
  let u (j : Fin n) := if p : j.val < k then f ⟨j.val,p⟩ else ∅
  refine ⟨u,?_,?_⟩
  · intro j
    unfold u
    split
    · exact g _
    · exact ⟨empty_subset _,Sep.empty⟩
  · intro a m
    obtain ⟨i,x⟩ := cover a m
    exact ⟨⟨i.val,i.isLt.trans_le le⟩,by simpa [u,i.isLt] using x⟩

lemma Colorable.both (p : Colorable m T) (q : Colorable n U)
    (u : T ⊆ S) (v : U ⊆ S) (w : ∀ a ∈ S, a ∈ T ∨ a ∈ U) : Colorable (m+n) S := by
  obtain ⟨f,g,b⟩ := p
  obtain ⟨t,h,c⟩ := q
  let z : Fin (m+n) → Finset Rect := Fin.addCases (motive := fun _ => Finset Rect) f t
  refine ⟨z,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [z,Fin.addCases_left]
      exact ⟨Subset.trans (g j).1 u,(g j).2⟩
    | right j =>
      simp only [z,Fin.addCases_right]
      exact ⟨Subset.trans (h j).1 v,(h j).2⟩
  · intro a e
    rcases w _ e with l|r
    · obtain ⟨j,jm⟩ := b _ l
      exact ⟨Fin.castAdd _ j,by simpa only [z,Fin.addCases_left] using jm⟩
    · obtain ⟨j,jm⟩ := c _ r
      exact ⟨Fin.natAdd _ j,by simpa only [z,Fin.addCases_right] using jm⟩

theorem Rows.numbered (r : Rows k S) : Colorable (25*k) S := by
  induction k generalizing S with
  | zero =>
    rw [Paint.Last.zero r]
    exact ⟨fun _ => ∅,fun _ => ⟨Subset.rfl,Sep.empty⟩,by simp⟩
  | succ k ih =>
    obtain ⟨T,u,r1,U,v,r2,g⟩ := r.strip
    rw [Nat.mul_succ]
    exact (ih r1).both (Paint.Last.painted r2) u v g

theorem Rows.round (r : Rows k S) (rest : ∀ T, Rows (Paint.defer k) T → Colorable n T) :
    Colorable (20+n) S := by
  obtain ⟨D,sub,g,u,legal,cover⟩ := Paint.one_round r
  let T := univ.biUnion u
  have subset : T ⊆ S := biUnion_subset.mpr fun i _ => (legal i).1
  have p : Colorable 20 T := by
    refine ⟨u,fun i => ⟨subset_biUnion_of_mem _ (mem_univ i),(legal i).2.1⟩,?_⟩
    intro a ma
    obtain ⟨i,_,m⟩ := mem_biUnion.mp ma
    exact ⟨i,m⟩
  apply p.both (rest D g) subset sub
  intro a ma
  rcases cover _ ma with d|⟨i,m⟩
  · exact .inr d
  · exact .inl (mem_biUnion.mpr ⟨i,mem_univ i,m⟩)

lemma Colorable.turn (p : Colorable k (S.image Rect.turn)) : Colorable k S := by
  obtain ⟨f,g,h⟩ := p
  refine ⟨fun i => (f i).image Rect.turn,?_,?_⟩
  · intro i
    have u := image_subset_image (f := Rect.turn) (g i).1
    exact ⟨by simpa [image_image,Function.comp_def] using u,(g i).2.turn⟩
  · intro a ma
    obtain ⟨i,m⟩ := h _ (mem_image_of_mem Rect.turn ma)
    exact ⟨i,mem_image.mpr ⟨_,m,rfl⟩⟩

lemma Colorable.group {S : Finset Rect} {u : Fin m → Finset Rect}
    (h : ∀ i, u i ⊆ S ∧ Colorable k (u i)) (g : ∀ a ∈ S, ∃ i, a ∈ u i) :
    Colorable (m*k) S := by
  have f : ∀ i, Colorable k (u i) := fun i => (h i).2
  unfold Colorable at f
  choose cols legal cover using f
  let e : Fin m × Fin k ≃ Fin (m*k) := finProdFinEquiv
  refine ⟨fun j => cols (e.symm j).1 (e.symm j).2,?_,?_⟩
  · intro j
    exact ⟨Subset.trans (legal _ _).1 (h _).1,(legal _ _).2⟩
  · intro a ma
    obtain ⟨i,m⟩ := g a ma
    obtain ⟨j,n⟩ := cover i a m
    exact ⟨e (i,j),by simpa using n⟩

end Guillotine
