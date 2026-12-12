module

public import MWISR.ShareGeometry

@[expose] public section

/-!
The load at scale w is bounded by the two side charges, the marked
vertical crossings, and the propagated crossing load from 4w.
-/
noncomputable section
open Classical Finset
namespace MWISR.ShareProof

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable (G : GeoCert s R m L) (a : Shares) (w : ℕ)

structure Prior : Prop where
  nn : ∀ i ∈ s, ∀ e, 0 ≤ a w i e
  bound : ∀ d, ∀ j ∈ s, G.removal j ≤ w → G.load a w d j ≤ 512 * (w : ℝ)

structure Row : Prop where
  nn : ∀ i ∈ s, ∀ e, 0 ≤ a w i e
  zero : ∀ i ∈ s, w < G.removal i → ∀ e, a w i e = 0
  sum : ∀ i ∈ s, (∑ e : Bool, a w i e) ≤ (m i : ℝ)
  transfer : ∀ i ∈ s, ∀ d, ¬(G.removal i = w ∧ d = true) →
    a w i d ≤ (m i : ℝ) * G.bill a (4*w) d i / (1024 * ((4*w : ℕ) : ℝ))

def baseCost (j i : ℕ) : ℝ :=
  if G.removal i = w ∧ (R i).VCross (R j) ∧ G.label i < G.label j ∧
     G.label j < G.label i + w ∧ ¬(R j).Y.Hit (G.mark i)
  then (m i : ℝ) else 0

def extra (d : Bool) (j i : ℕ) : ℝ :=
  if Chain G w d j i then
    (m i : ℝ) * G.bill a (4*w) d i / (1024 * ((4*w : ℕ) : ℝ))
  else 0

variable {G a w} {i j : ℕ} {d e : Bool}

lemma scale_pos (hw : w ∈ scales L) : 0 < w := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp hw
  positivity

lemma Prior.nonneg (P : Prior G a w) (d : Bool) (j : ℕ) :
    0 ≤ G.bill a w d j := by
  refine sum_nonneg fun i hi => sum_nonneg fun e _ => ?_
  split
  · exact P.nn i hi e
  · exact le_rfl

lemma Prior.bill_le (P : Prior G a w) (d : Bool) (hj : j ∈ s)
    (hr : G.removal j ≤ w) : G.bill a w d j ≤ 512 * (w : ℝ) := by
  refine le_trans ?_ (P.bound d j hj hr)
  refine sum_le_sum fun i hi => sum_le_sum fun e _ => ?_
  by_cases hn : G.narrow w d i j e
  · rw [ite_eq_left hn, ite_eq_left (narrow_wide hn)]
  · rw [ite_eq_right hn]
    split
    · exact P.nn i hi e
    · exact le_rfl

lemma base_nonneg (G : GeoCert s R m L) (w j i : ℕ) : 0 ≤ baseCost G w j i := by
  unfold baseCost
  split <;> positivity

lemma extra_nonneg (P : Prior G a (4*w)) (d : Bool) (j i : ℕ) :
    0 ≤ extra G a w d j i := by
  unfold extra
  split
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.nonneg d i)) (by positivity)
  · exact le_rfl

lemma extra_bound (P : Prior G a (4*w)) (hw : w ∈ scales L) (d : Bool)
    (hj : j ∈ s) (hr : G.removal j ≤ w) :
    (∑ i ∈ s, extra G a w d j i) ≤ 64 * (w : ℝ) := by
  have hw' := scale_pos hw
  have hu := P.bound d j hj (by omega)
  have hd := double_count (G := G) (a := a) (d := d) hw hj P.nn
  have h := hd.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  simp only [extra, div_eq_mul_inv]
  rw [← sum_filter, ← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h.trans (le_of_eq (by ring))

lemma sign_of_cross (hi : i ∈ s) (hj : j ∈ s) (hc : (R i).Cross (R j) d)
    (h : G.wide w d i j e) : e = d := by
  have h₁ := h.2.1
  cases d <;> cases e
  · rfl
  · have h₂ := G.inc j hj i hi ⟨hc.2,hc.1⟩
    simp [GeoCert.pos] at h₁
    omega
  · have h₂ := G.inc i hi j hj hc
    simp [GeoCert.pos] at h₁
    omega
  · rfl

lemma pair_bound (P : Prior G a (4*w)) (Q : Row G a w) (d : Bool)
    (hi : i ∈ s) (hj : j ∈ s) :
    (∑ e : Bool, if G.wide w d i j e then a w i e else 0)
    ≤ two G w j (R j) d i + baseCost G w j i + extra G a w d j i := by
  have ht := two_nn G w j (R j) d i
  have hb := base_nonneg G w j i
  have hx := extra_nonneg P d j i
  have hz := add_nonneg (add_nonneg ht hb) hx
  by_cases hr : G.removal i ≤ w
  · by_cases hp : ∃ e, G.wide w d i j e
    · obtain ⟨e,he⟩ := hp
      by_cases hc : (R i).Cross (R j) d
      · have hed := sign_of_cross hi hj hc he
        subst e
        rw [sum_eq_single_of_mem d (mem_univ d) (fun f _ hfd =>
          ite_eq_right (fun hf => hfd (sign_of_cross hi hj hc hf))), ite_eq_left he]
        by_cases hbase : G.removal i = w ∧ d = true
        · obtain ⟨hrw,rfl⟩ := hbase
          have hcost : baseCost G w j i = (m i : ℝ) :=
            ite_eq_left ⟨hrw,hc,he.2.1,he.2.2,he.1.2 rfl hrw⟩
          have hmass := (single_le_sum (f := a w i) (fun f _ => Q.nn i hi f)
            (mem_univ true)).trans (Q.sum i hi)
          linarith
        · have hchain : Chain G w d j i := ⟨hr,hc,he.2⟩
          have hpart : a w i d ≤ extra G a w d j i := by
            rw [extra, ite_eq_left hchain]
            exact Q.transfer i hi d hbase
          exact le_add_of_nonneg_of_le (add_nonneg ht hb) hpart
      · have hw := window hi hj hr he.2.1 he.2.2
        have hm := two_hit hw (noncrossing he.1.1 hc)
        have hl : (∑ f : Bool, if G.wide w d i j f then a w i f else 0)
            ≤ ∑ f : Bool, a w i f := by
          apply sum_le_sum
          intro f _
          split
          · exact le_rfl
          · exact Q.nn i hi f
        exact (hl.trans (Q.sum i hi)).trans
          (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hm hb) hx)
    · push Not at hp
      simpa [hp] using hz
  · have hv := Q.zero i hi (lt_of_not_ge hr)
    simpa [hv] using hz

lemma row_bound (P : Prior G a (4*w)) (Q : Row G a w) (hw : w ∈ scales L) :
    Prior G a w := by
  refine ⟨Q.nn, ?_⟩
  intro d j hj hr
  have hc : (∑ i ∈ s, baseCost G w j i) ≤ 256 * (w : ℝ) := by
    simp only [baseCost]
    rw [← sum_filter]
    exact_mod_cast G.base w hw j hj hr
  refine le_trans (sum_le_sum (s := s) (fun i hi => pair_bound P Q d hi hj)) ?_
  simp only [sum_add_distrib]
  linarith [two_bound G hw j (R j) d, extra_bound P hw d hj hr, Nat.cast_nonneg (α := ℝ) w]

end MWISR.ShareProof
