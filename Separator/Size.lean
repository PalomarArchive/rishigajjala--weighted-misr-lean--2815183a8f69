module

public import Separator.Balance
public import Separator.Expense

@[expose] public section

/-!
# Explicit bounds for the sample and separator
-/
open Classical Finset CutCount Bands
noncomputable section
namespace Short

def coefficient (k : ℕ) := (2048*k)^2
def sampleScale (k q h : ℕ) := q * (coefficient k * q * (h+1))

theorem coefficient_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ coefficient k := by
  change 0 < (2048*k)^2
  positivity

theorem sample_large {k q : ℕ} (h : ℕ) (hk : 1 ≤ k) (hq : 2 ≤ q) :
    2 ≤ sampleScale k q h := by
  have hc := coefficient_pos hk
  exact hq.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem separator_size {k q h s t u : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q)
    (sample : s ≤ 2 * sampleScale k q h * (h+1))
    (faces : t ≤ k * (s+1)) (small : u ≤ 512 * (t.sqrt + 1)) :
    u ≤ coefficient k * q * (h+1) := by
  let a := 2048*k*q*(h+1)
  have ha : 0 < a := by unfold a; positivity
  have eq : sampleScale k q h * (h+1) = a * a := by
    unfold sampleScale coefficient a
    ring
  have unit : 0 < a*a := by positivity
  rw [Nat.mul_assoc,eq] at sample
  have bound : t ≤ (2*k*a)*(2*k*a) := by
    calc
      t ≤ k * (s+1) := faces
      _ ≤ k * (3*(a*a)) := Nat.mul_le_mul_left k (by omega)
      _ = (3*k) * (a*a) := by ring
      _ ≤ (4*k*k) * (a*a) := Nat.mul_le_mul_right _ (by
        have hm := Nat.le_mul_of_pos_right (4*k) (show 0 < k from hk)
        omega)
      _ = _ := by ring
  have root := Nat.sqrt_le_sqrt bound
  rw [Nat.sqrt_eq] at root
  refine small.trans ?_
  have e : coefficient k * q * (h+1) = 2048*(k*a) := by
    unfold coefficient a
    ring
  rw [e]
  have hka : 0 < k*a := by positivity
  rw [Nat.mul_assoc] at root
  omega

theorem subpack {O S P : Ids} {R : Rect} {gx gy : Finset ℝ} {Q : Box}
    (sub : S ⊆ O) (dis : Disjoint O P)
    (fit : ∀ i ∈ O ∪ P, (R i).within Q ∧ OnGrid gx gy (R i))
    (pack : ∀ i ∈ O ∪ P, ∀ j ∈ O ∪ P, (R i).meets (R j) → i = j) :
    (∀ T ∈ S.image R ∪ P.image R, OnGrid gx gy T) ∧
    Pieces Q (S.image R ∪ P.image R) ∧ Disjoint (S.image R) (P.image R) := by
  have subs : S ∪ P ⊆ O ∪ P := union_subset (sub.trans subset_union_left) subset_union_right
  have eq : S.image R ∪ P.image R = (S ∪ P).image R := (image_union _ _).symm
  rw [eq]
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (fit i (subs hi)).2
  · intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (fit i (subs hi)).1
  · intro A ha B hb e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact congrArg R (pack i (subs hi) j (subs hj) e)
  rw [disjoint_left]
  intro T ht hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨j,hj,he⟩ := mem_image.mp hp
  have ij := pack i (mem_union_left _ (sub hi)) j (mem_union_right _ hj)
    (by rw [he]; exact meetSelf _)
  exact disjoint_left.mp dis (sub hi) (ij.symm ▸ hj)

end Short
