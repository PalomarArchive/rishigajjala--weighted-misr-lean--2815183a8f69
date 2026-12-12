module

public import MWISR.Interface

@[expose] public section

/-!
Two-point bounds and the propagation of the narrow load to the next
smaller scale. The direction of an arrow need not equal the sign of a share.
-/
noncomputable section
open Classical Finset
namespace MWISR.ShareProof

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}
variable (G : GeoCert s R m L)

lemma hit_of_spans {I J : Seg} {x : ℝ} (h : I.Spans J) (hx : J.Hit x) : I.Hit x :=
  ⟨h.1.le.trans hx.1, hx.2.trans h.2.le⟩

lemma axis_hit {B : Box} {d : Bool} {z t : ℝ}
    (hz : (B.axis d).Hit z) (ht : (B.axis (!d)).Hit t) :
    B.Hit (if d then (t,z) else (z,t)) := by
  cases d
  · exact ⟨hz,ht⟩
  · exact ⟨ht,hz⟩

def probe (A B : Box) (d upper : Bool) : Point :=
  let z := (A.axis d).lo
  let t := if upper then (B.axis (!d)).hi else (B.axis (!d)).lo
  if d then (t,z) else (z,t)

lemma hit_probes {A B U : Box} {d : Bool}
    (along : (U.axis d).Spans (A.axis d))
    (across : (B.axis (!d)).EndIn (U.axis (!d))) :
    U.Hit (probe A B d false) ∨ U.Hit (probe A B d true) := by
  have hz := hit_of_spans along (show (A.axis d).Hit (A.axis d).lo from
    ⟨le_rfl, (A.axis d).good⟩)
  rcases across with ht | ht
  · exact Or.inl (axis_hit hz ht)
  · exact Or.inr (axis_hit hz ht)

lemma noncrossing {A U : Box} {d : Bool} (h : U.Arrow A d) (hn : ¬ U.Cross A d) :
    U.Hit (probe A A d false) ∨ U.Hit (probe A A d true) := by
  apply hit_probes h.1
  have h' : ¬ (A.axis (!d)).Spans (U.axis (!d)) := fun hc => hn ⟨h.1,hc⟩
  have he := h.2
  have hu := (U.axis (!d)).good
  have ha := (A.axis (!d)).good
  unfold Seg.Spans at h'
  unfold Seg.EndIn Seg.Hit at he ⊢
  by_cases lo : (U.axis (!d)).lo ≤ (A.axis (!d)).lo
  · left
    refine ⟨lo, ?_⟩
    rcases he with he|he <;> linarith [he.1]
  · right
    have hh : (A.axis (!d)).hi ≤ (U.axis (!d)).hi :=
      le_of_not_gt fun hhi => h' ⟨lt_of_not_ge lo,hhi⟩
    refine ⟨?_, hh⟩
    rcases he with he|he <;> linarith [he.2]

lemma propagate_arrow {A B U : Box} {d : Bool} (h : B.Arrow U d)
    (hc : U.Cross A d) : B.Arrow A d := by
  refine ⟨⟨h.1.1.trans hc.1.1, hc.1.2.trans h.1.2⟩, ?_⟩
  rcases h.2 with ht|ht
  · exact Or.inl (hit_of_spans hc.2 ht)
  · exact Or.inr (hit_of_spans hc.2 ht)

def Window (w j i : ℕ) : Prop :=
  G.removal i ≤ w ∧ G.label j - w ≤ G.label i ∧ G.label i ≤ G.label j - w + 2*w

def Chain (w : ℕ) (d : Bool) (j i : ℕ) : Prop :=
  G.removal i ≤ w ∧ (R i).Cross (R j) d ∧
  G.pos d i < G.pos d j ∧ G.pos d j < G.pos d i + w

variable {G} {i j k w : ℕ} {d e : Bool}

lemma window (hi : i ∈ s) (hj : j ∈ s) (hr : G.removal i ≤ w)
    (h₁ : G.pos e i < G.pos e j) (h₂ : G.pos e j < G.pos e i + w) :
    Window G w j i := by
  have li := G.label_lt i hi
  have lj := G.label_lt j hj
  unfold Window
  cases e <;> simp [GeoCert.pos] at h₁ h₂ <;> omega

lemma narrow_wide (h : G.narrow w d i j e) : G.wide w d i j e := by
  obtain ⟨ha,h₁,h₂⟩ := h
  exact ⟨ha, by omega, by omega⟩

lemma propagate (hi : i ∈ s) (hj : j ∈ s)
    (hc : Chain G w d j i) (hn : G.narrow (4*w) d k i e) :
    G.wide (4*w) d k j e := by
  obtain ⟨_, hc, hi₁, hi₂⟩ := hc
  obtain ⟨⟨ha, hm⟩, hn₁, hn₂⟩ := hn
  refine ⟨⟨propagate_arrow ha hc, ?_⟩, ?_⟩
  · intro hd hr hx
    subst d
    exact hm rfl hr (hit_of_spans hc.1 hx)
  · have li := G.label_lt i hi
    have lj := G.label_lt j hj
    cases d <;> cases e <;>
      simp only [GeoCert.pos, ite_true, Bool.false_eq_true, ite_false] at * <;> omega

def cost (G : GeoCert s R m L) (w j : ℕ) (p : Point) (i : ℕ) : ℝ :=
  if Window G w j i ∧ (R i).Hit p then (m i : ℝ) else 0

def two (G : GeoCert s R m L) (w j : ℕ) (B : Box) (d : Bool) (i : ℕ) : ℝ :=
  cost G w j (probe (R j) B d false) i + cost G w j (probe (R j) B d true) i

lemma cost_nn (G : GeoCert s R m L) (w j : ℕ) (p : Point) (i : ℕ) :
    0 ≤ cost G w j p i := by
  unfold cost
  split <;> positivity

lemma two_nn (G : GeoCert s R m L) (w j : ℕ) (B : Box) (d : Bool) (i : ℕ) :
    0 ≤ two G w j B d i := add_nonneg (cost_nn ..) (cost_nn ..)

lemma two_hit {B : Box} (hw : Window G w j i)
    (h : (R i).Hit (probe (R j) B d false) ∨ (R i).Hit (probe (R j) B d true)) :
    (m i : ℝ) ≤ two G w j B d i := by
  unfold two
  rcases h with h|h
  · exact le_add_of_le_of_nonneg (by simp [cost, hw, h]) (cost_nn ..)
  · exact le_add_of_nonneg_of_le (cost_nn ..) (by simp [cost, hw, h])

lemma cost_bound (G : GeoCert s R m L) (hw : w ∈ scales L) (j : ℕ) (p : Point) :
    (∑ i ∈ s, cost G w j p i) ≤ 64 * (w : ℝ) := by
  simp only [cost, Window, and_assoc]
  rw [← sum_filter]
  exact_mod_cast G.depth w hw (G.label j - w) p

lemma two_bound (G : GeoCert s R m L) (hw : w ∈ scales L) (j : ℕ) (B : Box) (d : Bool) :
    (∑ i ∈ s, two G w j B d i) ≤ 128 * (w : ℝ) := by
  simp only [two, sum_add_distrib]
  linarith [cost_bound G hw j (probe (R j) B d false),
    cost_bound G hw j (probe (R j) B d true)]

lemma double_count {a : Shares} (hw : w ∈ scales L) (hj : j ∈ s)
    (hn : ∀ k ∈ s, ∀ e, 0 ≤ a (4*w) k e) :
    (∑ i ∈ s with Chain G w d j i, (m i : ℝ) * G.bill a (4*w) d i)
      ≤ 128 * (w : ℝ) * G.load a (4*w) d j := by
  simp only [GeoCert.bill, GeoCert.load, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  let z : ℝ := if G.wide (4*w) d k j e then a (4*w) k e else 0
  have hz : 0 ≤ z := by
    dsimp [z]
    split
    · exact hn k hk e
    · exact le_rfl
  calc
    _ ≤ ∑ i ∈ s with Chain G w d j i, two G w j (R k) d i * z := by
      refine sum_le_sum fun i h => ?_
      obtain ⟨hi,hc⟩ := mem_filter.mp h
      by_cases hki : G.narrow (4*w) d k i e
      · have hz' : z = a (4*w) k e := ite_eq_left (propagate hi hj hc hki)
        have hc' := window hi hj hc.1 hc.2.2.1 hc.2.2.2
        have hp := hit_probes hc.2.1.1 hki.1.1.2
        rw [ite_eq_left hki, hz']
        exact mul_le_mul_of_nonneg_right (two_hit hc' hp) (hn k hk e)
      · rw [ite_eq_right hki, mul_zero]
        exact mul_nonneg (two_nn ..) hz
    _ ≤ ∑ i ∈ s, two G w j (R k) d i * z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        mul_nonneg (two_nn ..) hz
    _ ≤ 128 * (w : ℝ) * z := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (two_bound G hw j (R k) d) hz

end MWISR.ShareProof
