module

public import Small.Components

@[expose] public section

/-!
# Combining component tables

Merge one component at a time, retaining one row per pair of totals
after every merge.
-/
open Classical Finset
noncomputable section
namespace Short

def pairs (L M : Finset Ids) : Finset Ids :=
  (L ×ˢ M).image fun p => p.1 ∪ p.2

def combine (B : Problem) (f : Layer.Solver) : List Ids → Finset Ids
  | [] => {∅}
  | C :: L => Layer.retain B.w (pairs (f C) (combine B f L))

variable {B : Problem} {f : Layer.Solver} {I U V W C : Ids} {L : List Ids}
  {X Y : Finset Ids} {a : ℝ} {J : ℕ}

theorem Legal.sub (g : Legal B V X) (s : V ⊆ W) : Legal B W X :=
  fun i hi => ⟨(g i hi).1.trans s,(g i hi).2⟩

theorem Legal.retain_card (g : Legal B U X) (b : ∀ i ∈ U, ∀ q, B.w q i ≤ J) :
    (Layer.retain B.w X).card ≤ (U.card * J + 1)^2 := by
  apply Layer.retain_card
  intro I hi q
  have le := sum_le_card_nsmul U (B.w q) J (fun i h => b i h q)
  exact (total_sub B.w q (g I hi).1).trans le

theorem pairs_card (X Y : Finset Ids) : (pairs X Y).card ≤ X.card * Y.card :=
  card_image_le.trans (card_product _ _).le

theorem pairs_legal (h : Separate B V W) (x : Legal B V X) (y : Legal B W Y) :
    Legal B (V ∪ W) (pairs X Y) := by
  intro I hi
  obtain ⟨⟨A,M⟩,am,rfl⟩ := mem_image.mp hi
  obtain ⟨sa,pa⟩ := x A (mem_product.mp am).1
  obtain ⟨sm,pm⟩ := y M (mem_product.mp am).2
  exact ⟨union_subset_union sa sm,(h.small sa sm).packed pa pm⟩

theorem head_tail (p : (C :: L).Pairwise (Separate B)) : Separate B C (cover L) := by
  intro i hi j hj
  obtain ⟨T,ht,e⟩ := mem_cover.mp hj
  exact (List.pairwise_cons.mp p).1 T ht i hi j e

theorem combine_legal (leg : ∀ V, Legal B V (f V)) (p : L.Pairwise (Separate B)) :
    Legal B (cover L) (combine B f L) := by
  induction L with
  | nil =>
    intro I hi
    have : I = ∅ := mem_singleton.mp hi
    subst I
    exact ⟨empty_subset _,pack_small B (by simp)⟩
  | cons C L ih =>
    rw [cover_cons,combine]
    exact legal_retain (pairs_legal (head_tail p) (leg C) (ih (List.pairwise_cons.mp p).2))

theorem combine_card (leg : ∀ V, Legal B V (f V)) (p : L.Pairwise (Separate B))
    (s : cover L ⊆ U) (b : ∀ i ∈ U, ∀ q, B.w q i ≤ J) :
    (combine B f L).card ≤ (U.card * J + 1)^2 := by
  cases L with
  | nil => rw [combine,card_singleton]; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  | cons C L =>
    rw [combine]
    rw [cover_cons] at s
    have ok := pairs_legal (head_tail p) (leg C)
      (combine_legal leg (List.pairwise_cons.mp p).2)
    exact (ok.sub s).retain_card b

theorem combine_works (leg : ∀ V, Legal B V (f V)) (p : L.Pairwise (Separate B))
    (works : ∀ C ∈ L, ∃ Y ∈ f C, Layer.preserves B.w a (I ∩ C) Y) :
    ∃ Y ∈ combine B f L, Layer.preserves B.w a (I ∩ cover L) Y := by
  induction L with
  | nil =>
    refine ⟨∅,mem_singleton_self _,?_⟩
    simp [cover_nil,Layer.preserves,Layer.total]
  | cons C L ih =>
    have tail := (List.pairwise_cons.mp p).2
    obtain ⟨A,ha,wa⟩ := works C List.mem_cons_self
    obtain ⟨M,hm,wm⟩ := ih tail (fun T ht => works T (List.mem_cons_of_mem _ ht))
    have sep := head_tail p
    have d : Disjoint (I ∩ C) (I ∩ cover L) := (sep.small inter_subset_right inter_subset_right).disjoint
    have e := (sep.small (leg _ _ ha).1 (combine_legal leg tail _ hm).1).disjoint
    rw [cover_cons,inter_union_distrib_left,combine]
    apply pass_retain
    exact ⟨A ∪ M,mem_image.mpr ⟨(A,M),mem_product.mpr ⟨ha,hm⟩,rfl⟩,
      sum_preserves _ wa wm d e⟩

end Short
