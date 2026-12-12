module

public import Global.Constants
public import Double.Total

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}
variable {R T : Trace} {v' : Value} {W : ℝ}

abbrev AtRoot (A : Board) (B : Trial) (F : IDSet) (v : Value) (R : Trace) :=
  Score A B F v A.scale.D A.scale.D A.outer F R

lemma root_scheme (h : A.Valid) (s : AtRoot A B F v R) :
    Scheme A.scale.L F A.rect A.w R.marks := by
  refine ⟨fun _ hp => (s.geometry _ hp).1,fun x y => ?_⟩
  exact (Nat.cast_le.mpr (s.depth x y)).trans h.scales.depth

lemma root_bill (h : A.Valid) (s : AtRoot A B F v R)
    (w : 0 ≤ W) (price : A.cloud.total ≤ (A.scale.D:ℝ)^3*W) (le : A.W F ≤ W) :
    bill R.marks ≤ 2*(A.scale.L/A.scale.Γ)*W :=
  s.cap.trans (h.scales.bill_bound w ((h.total _).trans price) le)

lemma marked_bound (h : A.Valid) (p : A.Packing F A.outer)
    (s : AtRoot A B F v R) (t : AtRoot A.turn B F v' T)
    (w : 0 ≤ W) (price : A.cloud.total ≤ (A.scale.D:ℝ)^3*W) (le : A.W F ≤ W) :
    Pays F A.w (fun i => Mark R.marks (A.rect i) (A.w i) ∧
      Mark T.marks (A.rect i).turn (A.w i))
      (8*A.scale.L^4 * (4*(A.scale.L/A.scale.Γ)) * W) := by
  intro E sub mark
  have k := solveDoubleCutBound _ F E _ _ R.marks T.marks h.scales.ltwo
    (h.nn p.sub) p.disjoint sub (root_scheme h s) (root_scheme h.transpose t) mark
  have ht : bill T.marks ≤ 2*(A.scale.L/A.scale.Γ)*W := root_bill (A := A.turn) h.transpose t w price le
  have hs := root_bill h s w price le
  rw [mul_assoc (8 * A.scale.L^4)]
  refine k.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change bill R.marks + bill T.marks ≤ _
  linarith only [ht,hs]

lemma paySubset (h : A.Valid) (p : A.Packing F A.outer)
    (sub : U ⊆ F) (le : A.W U ≤ W) : Pays F A.w (fun i => i ∈ U) W := by
  intro I _ incl
  exact (h.monoW (sub.trans p.sub) (fun i hi => incl i hi)).trans le

lemma root_union (h : A.Valid) (p : A.Packing F A.outer)
    (s : AtRoot A B F v R) (t : AtRoot A.turn B F v' T)
    (w : 0 ≤ W) (price : A.cloud.total ≤ (A.scale.D:ℝ)^3*W) (le : A.W F ≤ W)
    (trial : (1-2*A.scale.α)*W ≤ A.W F) :
    (1-3*A.scale.α)*W ≤ A.W R.keep + A.W T.keep := by
  have direct := mul_le_mul_of_nonneg_left le (effort_nn h A.scale.D A.scale.D)
  have saved := (paySubset h p s.kept le_rfl).either (paySubset h p t.kept le_rfl)
  have dead := (paySubset h p s.lost (s.direct.trans direct)).either
    (paySubset h p t.lost (t.direct.trans direct))
  have hit := marked_bound h p s t w price le
  have all := (saved.either (dead.either hit)) F (Subset.refl _) (by
    intro i hi
    rcases s.cover i hi with k|l|m
    · exact .inl (.inl k)
    · exact .inr (.inl (.inl l))
    rcases t.cover i hi with k|l|n
    · exact .inl (.inr k)
    · exact .inr (.inl (.inr l))
    · exact .inr (.inr ⟨m,n⟩))
  change A.W F ≤ _ at all
  linarith only [trial,all,mul_le_mul_of_nonneg_right h.scales.cost w]

/-- Both direction tables can be computed independently. -/
theorem compare (h : A.Valid) (b : B.Valid A) (p : A.Packing F A.outer)
    (small : PartitionTheorem) (big : BigTheorem)
    (V : Bellman A B v) (V' : Bellman A.turn B v')
    (pending : ∀ i ∈ F, 0 < B.tag i)
    (price : A.cloud.total ≤ (A.scale.D:ℝ)^3*W) (le : A.W F ≤ W)
    (trial : (1-2*A.scale.α)*W ≤ A.W F)
    {ε : ℝ} (he : 0 < ε) (tune : 10*(2+ε)*A.scale.α ≤ ε) :
    W / (2+ε) ≤ max (v A.scale.D A.outer) (v' A.scale.D A.outer.turn) := by
  obtain ⟨R,s⟩ := full_trace h b p V small big pending
  obtain ⟨T,t⟩ := full_trace h.transpose b.transpose p.transpose V' small big pending
  have w := (h.profit p.sub).trans le
  have bound := root_union h p s t w price le trial
  apply h.scales.ratio_bound w he tune
  apply (mul_le_mul_of_nonneg_left bound h.scales.keep).trans
  rw [mul_add,two_mul (max _ _)]
  exact add_le_add (s.value.trans (le_max_left _ _)) (t.value.trans (le_max_right _ _))

end GridMW
