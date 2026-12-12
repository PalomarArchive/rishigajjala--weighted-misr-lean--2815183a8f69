module

public import Inner.Comparison

@[expose] public section

/-!
# A single rounding budget for the two kinds of entries

The local theorem preserves the sum of the rounded protected prices and
loses at most an α fraction of the rounded ordinary value. Rounding down
costs at most one unit per member of the comparison. A single ordinary
member suffices to pay this second cost.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.Inner.Task

variable {t : Task} {H I Y : IDSet} {C : Finset Box} {n : ℕ}

def earned (t : Task) (q : Bool) (I : IDSet) :=
  (Layer.total t.profit q I : ℝ) * t.unit

def credit (t : Task) (n : ℕ) := (t.amount n : ℝ) * t.unit

lemma earned_sum (t : Task) (q : Bool) (I : IDSet) :
    t.earned q I = ∑ n ∈ I, (t.profit q n : ℝ) * t.unit := by
  rw [earned,Layer.total,Nat.cast_sum,sum_mul]

lemma both (t : Task) (I : IDSet) :
    t.earned false I + t.earned true I = ∑ n ∈ I, t.credit n := by
  rw [earned_sum,earned_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n _
  by_cases h : n ∈ t.prot <;> simp [profit,h,credit]

lemma Valid.credit_le (v : t.Valid) (m : n ∈ t.all) : t.credit n ≤ t.value n :=
  (le_div_iff₀ v.unit_pos).mp (Nat.floor_le (div_nonneg (v.price m).1 v.unit_pos.le))

lemma Valid.error (v : t.Valid) (n : ℕ) : t.value n ≤ t.credit n + t.unit := by
  have l := ((div_lt_iff₀ v.unit_pos).mp (Nat.lt_floor_add_one (t.value n / t.unit))).le
  rw [add_mul,one_mul] at l
  exact l

lemma Valid.realized (v : t.Valid) (s : I ⊆ t.all) :
    t.earned false I + t.earned true I ≤ t.total I := by
  rw [both]
  exact sum_le_sum fun _ m => v.credit_le (s m)

lemma Valid.loss (v : t.Valid) (s : I ⊆ t.all) (p : PackingGrid.Packed t.plane I) :
    t.total I ≤ t.earned false I + t.earned true I + t.A.scale.α * t.B.lower t.j := by
  rw [both]
  calc
    t.total I ≤ ∑ n ∈ I, (t.credit n + t.unit) := sum_le_sum fun n _ => v.error n
    _ = (∑ n ∈ I, t.credit n) + (I.card : ℝ) * t.unit := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ (∑ n ∈ I, t.credit n) + (t.G : ℝ) * t.unit :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (v.count s p)) v.unit_pos.le) _
    _ = _ := by rw [unit,mul_div_cancel₀ _ t.G_pos.ne']

lemma Comparison.regular (c : t.Comparison H C) (v : t.Valid) :
    t.earned false (t.plan H C) ≤ t.A.W H := by
  rw [earned_sum,c.split]
  have e : (∑ P ∈ C, (t.profit false (t.place P) : ℝ) * t.unit) = 0 :=
    sum_eq_zero (fun _ p => by simp [profit,c.protected p])
  rw [e,add_zero]
  apply sum_le_sum
  intro i m
  rw [profit,ite_eq_right (c.only_ordinary m)]
  have z : t.label i ∈ t.all := mem_union_left _ (c.ordinary m)
  have g := v.credit_le z
  rw [value,label_payload (c.labels m),Board.W,sum_singleton] at g
  exact g

lemma Valid.transfer (v : t.Valid)
    (p : Layer.preserves t.profit (1-t.A.scale.α) I Y) :
    (1-t.A.scale.α) * t.earned false I ≤ t.earned false Y ∧
    t.earned true I ≤ t.earned true Y := by
  constructor
  · rw [earned,earned,← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.1 v.unit_pos.le
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p.2) v.unit_pos.le

lemma Comparison.pass (c : t.Comparison H C) (v : t.Valid) (s : Y ⊆ t.all)
    (p : Layer.preserves t.profit (1-t.A.scale.α) (t.plan H C) Y) :
    (1-2*t.A.scale.α) * t.A.W H + (∑ P ∈ C, t.A.W (t.old P)) ≤ t.total Y := by
  have round := v.loss c.sub c.packed
  rw [c.total] at round
  have x := mul_le_mul_of_nonneg_left (c.afford v) v.h.scales.pos.le
  have y := mul_le_mul_of_nonneg_left (c.regular v) v.h.scales.pos.le
  obtain ⟨a,b⟩ := v.transfer p
  linarith only [round,x,y,a,b,v.realized s]

end GridMW.Inner.Task
