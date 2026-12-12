module

public import Markers.Guarantee
public import Bands.Choice

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

namespace LineCover

open MWISR

variable {s t u : Family} {R : Rectangles} {w : Values}
  {i j n k : ℕ} {p : Point} {P Q : Point → Prop}

/-! A priced point uses coordinates of lower left corners. Prices can
be consolidated at a single representative for each point clique. -/
abbrev Entries := List (Point × ℝ)

def amount (P : Point → Prop) : Entries → ℝ
  | [] => 0
  | (p,v)::l => (if P p then v else 0) + amount P l

def total := amount fun _ => True

def Valid (s : Family) (R : Rectangles) (l : Entries) : Prop :=
  ∀ e ∈ l, 0 ≤ e.2 ∧ ∃ ij ∈ s ×ˢ s, pointOf R ij = e.1

def Covers (s : Family) (R : Rectangles) (w : Values) (l : Entries) :=
  ∀ i ∈ s, w i ≤ amount (R i).Hit l

variable {a b : Entries}

@[simp] lemma amount_append (P : Point → Prop) (a b : Entries) :
    amount P (a ++ b) = amount P a + amount P b := by
  induction a with
  | nil => simp [amount]
  | cons e a ih => simp [amount,ih,add_assoc]

@[simp] lemma total_append (a b : Entries) :
    total (a ++ b) = total a + total b := amount_append _ _ _

lemma Valid.append (h : Valid s R a) (g : Valid s R b) : Valid s R (a ++ b) := by
  intro e m
  exact (List.mem_append.mp m).elim (h e) (g e)

lemma Valid.mono (h : Valid s R a) (sub : s ⊆ t) : Valid t R a := by
  intro e m
  obtain ⟨p,ij,q,c⟩ := h _ m
  exact ⟨p,ij,product_subset_product sub sub q,c⟩

lemma Valid.nn (h : Valid s R a) (P : Point → Prop) : 0 ≤ amount P a := by
  induction a with
  | nil => exact le_rfl
  | cons e l ih =>
    have u := (h e (by simp)).1
    have t := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    rw [amount]
    apply add_nonneg _ t
    split_ifs <;> first | assumption | exact le_rfl

lemma Valid.le (h : Valid s R a) (P : Point → Prop) : amount P a ≤ total a := by
  induction a with
  | nil => exact le_rfl
  | cons e l ih =>
    have u := (h e (by simp)).1
    have t := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    simp only [total,amount,ite_true] at t ⊢
    apply add_le_add _ t
    split_ifs <;> first | exact le_rfl | exact u

lemma split (h : ∀ e ∈ a, P e.1 ↔ ¬ Q e.1) :
    amount P a + amount Q a = total a := by
  induction a with
  | nil => simp [total,amount]
  | cons e l ih =>
    have u := h e (by simp)
    have t := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    simp only [total,amount,ite_true] at t ⊢
    by_cases v : Q e.1 <;> simp [u,v] <;> linarith

def pricesOf (s : Family) (R : Rectangles) (l : Entries) (u : Atom) :=
  amount (fun p => cliqueAt s R p = u) l

lemma aggregate (h : Valid s R a) (f : Atom → Prop) [DecidablePred f] :
    (∑ u ∈ rows s R with f u, pricesOf s R a u) =
       amount (fun p => f (cliqueAt s R p)) a := by
  induction a with
  | nil => simp [pricesOf,amount]
  | cons e l ih =>
    obtain ⟨_,ij,m,eq⟩ := h e (by simp)
    have mem : cliqueAt s R e.1 ∈ rows s R := mem_image.mpr ⟨ij,m,by rw [eq]⟩
    have t := ih (fun z m => h z (List.mem_cons_of_mem _ m))
    simp only [pricesOf,amount,sum_add_distrib] at t ⊢
    rw [t]
    congr 1
    by_cases y : f (cliqueAt s R e.1)
    · rw [sum_eq_single_of_mem _ (mem_filter.mpr ⟨mem,y⟩)]
      · simp [y]
      · intro x _ ne
        exact ite_eq_right (Ne.symm ne)
    · rw [ite_eq_right y]
      apply sum_eq_zero
      intro x mx
      apply ite_eq_right
      intro eqx
      exact y (eqx.symm ▸ (mem_filter.mp mx).2)

theorem aggregate_total (h : Valid s R a) :
    (∑ u ∈ rows s R, pricesOf s R a u) = total a := by
  simpa [total] using aggregate h (fun _ => True)

theorem aggregate_hit (h : Valid s R a) (m : i ∈ s) :
    (∑ u ∈ rows s R with i ∈ u, pricesOf s R a u) = amount (R i).Hit a := by
  refine (aggregate h (fun u => i ∈ u)).trans ?_
  congr 1
  funext p
  simp [cliqueAt,m]

lemma packing_mono {A : Family} (h : A ∈ packings s R) (sub : s ⊆ t) :
    A ∈ packings t R :=
  mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (legal_sub h) sub),(mem_filter.mp h).2⟩

lemma packing_add {A B : Family} (h : A ∈ packings s R) (g : B ∈ packings t R)
    (d : ∀ i ∈ s, ∀ j ∈ t, ¬(R i).Meets (R j)) (w : Values) :
    A ∪ B ∈ packings (s ∪ t) R ∧
      (∑ i ∈ A ∪ B, w i) = (∑ i ∈ A, w i) + ∑ i ∈ B, w i := by
  have x : Disjoint A B := by
    apply disjoint_left.mpr
    intro i m n
    exact d i (legal_sub h m) i (legal_sub g n) ⟨_,PackingLP.corner _,PackingLP.corner _⟩
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union (legal_sub h) (legal_sub g)),?_⟩,
    sum_union x⟩
  intro i a j b e
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
  · exact (mem_filter.mp h).2 _ a _ b e
  · exact d _ (legal_sub h a) _ (legal_sub g b)
  · rintro ⟨p,u,v⟩
    exact d _ (legal_sub h b) _ (legal_sub g a) ⟨p,v,u⟩
  · exact (mem_filter.mp g).2 _ a _ b e

end LineCover

end GridMW
