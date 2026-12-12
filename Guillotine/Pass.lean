module

public import Guillotine.Interface
public import Mathlib.Tactic.Choose

@[expose] public section

noncomputable section
namespace Guillotine
open Finset
open scoped Classical

namespace Paint
variable {k d c : ℕ} {A B C D S : Finset Rect} {q a : Rect}
  {σ J : Type} {ok : σ → Prop} {allow : σ → Fin c → Rect → Prop}
  {s t : σ} {f : J → Fin c} {U : J → Finset Rect} {X Y : J → Cuts}

/-! A legal assignment at one row. The incoming restrictions are indexed
by colors. To process a child, pass on those restrictions and the cuts
of each plan in its own color. -/

def Pass (ok : σ → Prop) (allow : σ → Fin c → Rect → Prop)
    (s : σ) (q : Rect) (f : J → Fin c) (X Y : J → Cuts) : Prop :=
  ∃ t, ok t ∧ (∀ i a, a.Within q → allow t i a → allow s i a) ∧
    ∀ j a, a.Within q → allow t (f j) a → Avoid a.x (X j q) ∧ Avoid a.y (Y j q)

def Step (d : ℕ) (ok : σ → Prop) (allow : σ → Fin c → Rect → Prop)
    (s : σ) (A C : Finset Rect) : Prop :=
  ∃ D ⊆ A, D.card ≤ d ∧
    ∃ (U : Fin c → Finset Rect) (X Y : Fin c → Cuts),
      (∀ i, U i ⊆ A ∧ Plan (U i) C (X i) (Y i) ∧ (∀ a ∈ U i, allow s i a)) ∧
      (∀ a ∈ A, a ∈ D ∨ ∃ i, a ∈ U i) ∧
      ∀ q ∈ C, Pass ok allow s q id X Y

def use {α : Type} (f : J → Fin c) (u : J → α) (z : α) (i : Fin c) :=
  if h : ∃ j, f j = i then u h.choose else z

lemma used {α : Type} (inj : Function.Injective f) (u : J → α) (z : α) (j : J) :
    use f u z (f j) = u j := by
  have h : ∃ k, f k = f j := ⟨j,rfl⟩
  rw [use,dite_eq_left h,inj h.choose_spec]

lemma avoid_empty (I : Iv) : Avoid I ∅ := by simp [Avoid]

lemma assign (v : Local A C) (sub : D ⊆ A) (count : D.card ≤ d)
    (inj : Function.Injective f) (plans : ∀ j, U j ⊆ A ∧ Plan (U j) C (X j) (Y j))
    (fresh : ∀ j, ∀ a ∈ U j, allow s (f j) a)
    (all : ∀ a ∈ A, a ∈ D ∨ ∃ j, a ∈ U j)
    (pass : ∀ q ∈ C, Pass ok allow s q f X Y) :
    Step d ok allow s A C := by
  refine ⟨D,sub,count,use f U ∅,use f X (fun _ => ∅),use f Y (fun _ => ∅),?_,?_,?_⟩
  · intro i
    by_cases h : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := h
      rw [used inj,used inj,used inj]
      exact ⟨(plans j).1,(plans j).2,fresh j⟩
    · simp only [use,dite_eq_right h]
      refine ⟨empty_subset _,?_,by simp⟩
      intro F w good _
      rw [empty_union]
      exact v.sep.compose w good
  · intro a m
    rcases all a m with e|⟨j,e⟩
    · exact .inl e
    · exact .inr ⟨f j,by rwa [used inj]⟩
  · intro q mq
    obtain ⟨t,h,g,p⟩ := pass q mq
    refine ⟨t,h,g,?_⟩
    intro i a w b
    by_cases h : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := h
      rw [used inj,used inj]
      exact p j a w b
    · simp only [use,dite_eq_right h]
      exact ⟨avoid_empty _,avoid_empty _⟩

lemma assign_one {i : Fin c} {B : Finset Rect} {x y : Cuts}
    (v : Local A C) (sub : D ⊆ A) (count : D.card ≤ d) (u : B ⊆ A)
    (plan : Plan B C x y) (fresh : ∀ a ∈ B, allow s i a)
    (all : ∀ a ∈ A, a ∈ D ∨ a ∈ B)
    (pass : ∀ q ∈ C, ∃ t, ok t ∧ (∀ j a, a.Within q → allow t j a → allow s j a) ∧
      ∀ a, a.Within q → allow t i a → Avoid a.x (x q) ∧ Avoid a.y (y q)) :
    Step d ok allow s A C := by
  apply assign (U := fun _ : Unit => B) (X := fun _ => x) (Y := fun _ => y)
    (f := fun _ => i) v sub count (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨u,plan⟩) (fun _ => fresh)
  · exact fun a m => (all a m).imp_right (fun g => ⟨(),g⟩)
  · intro q m
    obtain ⟨t,tok,g,h⟩ := pass _ m
    exact ⟨t,tok,g,fun _ => h⟩

def Painted (d : ℕ) (allow : σ → Fin c → Rect → Prop) (s : σ) (S : Finset Rect) : Prop :=
  ∃ D ⊆ S, Rows d D ∧ ∃ U : Fin c → Finset Rect,
    (∀ i, U i ⊆ S ∧ Sep (U i) ∧ ∀ a ∈ U i, allow s i a) ∧
    ∀ a ∈ S, a ∈ D ∨ ∃ i, a ∈ U i

theorem traverse (step : ∀ {A C : Finset Rect}, Local A C → A.card ≤ k →
    ∀ s, ok s → Step d ok allow s A C) (r : Rows k S) (gs : ok s) :
    Painted d allow s S := by
  induction r generalizing s with
  | @node A C F v size w _ ih =>
    obtain ⟨D,sub,cnt,U,X,Y,plan,cover,pass⟩ := step v size s gs
    have children : ∀ q ∈ C, ∃ D' ⊆ F q, Rows d D' ∧
        ∃ L : Fin c → Finset Rect, (∀ i, L i ⊆ F q ∧ Sep (L i) ∧
          ∀ a ∈ L i, allow s i a ∧ Avoid a.x (X i q) ∧ Avoid a.y (Y i q)) ∧
          ∀ a ∈ F q, a ∈ D' ∨ ∃ i, a ∈ L i := by
      intro q m
      obtain ⟨t,g,p,h⟩ := pass q m
      obtain ⟨E,u,small,V,legal,cv⟩ := ih q m g
      refine ⟨E,u,small,V,?_,cv⟩
      intro i
      obtain ⟨sub1,sep,adm⟩ := legal i
      refine ⟨sub1,sep,?_⟩
      intro a ma
      have win := w q m a (sub1 ma)
      exact ⟨p i a win (adm _ ma),h i a win (adm _ ma)⟩
    choose! E es er V good cv using children
    refine ⟨D ∪ C.biUnion E,union_subset_union sub ?_,
      Rows.node (v.sub sub) cnt (F := E) ?_ er,fun i => U i ∪ C.biUnion (fun q => V q i),?_,?_⟩
    · exact biUnion_subset.mpr fun q m => Subset.trans (es q m)
        (subset_biUnion_of_mem F m)
    · exact fun q m a ma => w q m a (es q m ma)
    · intro i
      obtain ⟨u,p,h⟩ := plan i
      refine ⟨union_subset_union u ?_, p (fun q => V q i) ?_ ?_ ?_,?_⟩
      · exact biUnion_subset.mpr fun q m => Subset.trans (good q m i).1
          (subset_biUnion_of_mem F m)
      · exact fun q m a ma => w q m a ((good q m i).1 ma)
      · exact fun q m => (good q m i).2.1
      · exact fun q m a ma => ((good q m i).2.2 a ma).2
      · intro a ma
        rcases mem_union.mp ma with g|g
        · exact h a g
        obtain ⟨q,m,t⟩ := mem_biUnion.mp g
        exact ((good q m i).2.2 a t).1
    · intro a ma
      rcases mem_union.mp ma with g|g
      · rcases cover a g with bad|⟨i,keep⟩
        · exact .inl (mem_union_left _ bad)
        · exact .inr ⟨i,mem_union_left _ keep⟩
      · obtain ⟨q,m,t⟩ := mem_biUnion.mp g
        rcases cv q m a t with bad|⟨i,keep⟩
        · exact .inl (mem_union_right _ (mem_biUnion.mpr ⟨q,m,bad⟩))
        · exact .inr ⟨i,mem_union_right _ (mem_biUnion.mpr ⟨q,m,keep⟩)⟩

end Paint

end Guillotine
