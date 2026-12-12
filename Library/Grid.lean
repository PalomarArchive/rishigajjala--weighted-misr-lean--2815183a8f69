module

public import GridChallenge
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Proofs of all the anchor grid assertions. -/
open Classical Finset
noncomputable section
namespace PackingGrid

variable {G : Finset ℝ} {x y : ℝ} {D : Plane} {i j : ℕ} {a : Bool}

lemma monotone_before (G : Finset ℝ) (h : x ≤ y) : before G x ≤ before G y :=
  card_le_card (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    lt_of_lt_of_le (mem_filter.mp hz).2 h⟩)

lemma grow {z : ℝ} (hz : z ∈ G) (h : x ≤ z) (e : z < y) :
    before G x < before G y := by
  apply card_lt_card
  refine ⟨fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,
    ((mem_filter.mp hw).2.trans_le h).trans e⟩, ?_⟩
  exact fun bad => (not_lt.mpr h) (mem_filter.mp
    (bad (mem_filter.mpr ⟨hz,e⟩))).2

lemma ends_ordered (G : Finset ℝ) (h : x ≤ y) : upper G x ≤ lower G y := by
  have hh := monotone_before G h
  unfold upper lower
  split_ifs with hx hy hy
  · omega
  · have hxy := lt_of_le_of_ne h (fun e => hy (e ▸ hx))
    have := grow hx le_rfl hxy
    omega
  · omega
  · omega

lemma starts_ordered (G : Finset ℝ) (h : x < y) : lower G x ≤ upper G y := by
  unfold lower upper
  by_cases hx : x ∈ G
  · have := grow hx le_rfl h
    split_ifs <;> omega
  · have := monotone_before G h.le
    split_ifs <;> omega

lemma equal_endpoints (e : upper G x = lower G y) :
    x ∉ G ∧ y ∉ G ∧ before G x = before G y := by
  unfold upper lower at e
  split_ifs at e <;> simp_all <;> omega

lemma size_pos (el : Eligible D i) (a : Bool) : left D i a < right D i a := by
  let J := D.rect i a
  let A := D.anchor a
  obtain ⟨z,hz,lz,zh⟩ := el a
  apply lt_of_le_of_ne (starts_ordered A J.positive)
  intro e
  obtain ⟨nh,_,be⟩ := equal_endpoints e.symm
  have zh' : z < J.hi := lt_of_le_of_ne zh (fun q => nh (q ▸ hz))
  exact (grow hz lz zh').ne be.symm

lemma contact_of_meets (h : Meets D i j) : Contact D i j := by
  intro k
  obtain ⟨z,iz,jz⟩ := h k
  exact ⟨starts_ordered _ (iz.1.trans jz.2), starts_ordered _ (jz.1.trans iz.2)⟩

lemma overlap_1d {I J : Span} (h : I.lo < J.hi) (k : J.lo < I.hi) :
    ∃ z, Hit I z ∧ Hit J z := by
  have b : max I.lo J.lo < min I.hi J.hi :=
    max_lt (lt_min I.positive h) (lt_min k J.positive)
  obtain ⟨z,l,u⟩ := exists_between b
  exact ⟨z,⟨(max_lt_iff.mp l).1, (lt_min_iff.mp u).1⟩,
    (max_lt_iff.mp l).2,(lt_min_iff.mp u).2⟩

lemma overlap_at (h : left D i a < right D j a) :
    (D.rect i a).lo < (D.rect j a).hi :=
  lt_of_not_ge (fun bad => (not_le.mpr h) (ends_ordered _ bad))

lemma meet_of_overlap (h : InteriorOverlap D i j) : Meets D i j :=
  fun k => overlap_1d (overlap_at (h k).1) (overlap_at (h k).2)

lemma side_test (ei : Eligible D i) (ej : Eligible D j) (c : OnSide D i j a) :
    (¬Meets D i j ↔ (D.rect i a).hi ≤ (D.rect j a).lo) := by
  constructor
  · intro hn
    by_contra! lt
    apply hn
    intro s
    by_cases eq : s = a
    · subst s
      have h : left D i a < right D j a :=
        lt_trans (size_pos ei a) (c.1.trans_lt (size_pos ej a))
      exact overlap_1d (overlap_at h) lt
    · have : s = !a := by cases s <;> cases a <;> simp_all
      subst s
      exact overlap_1d (overlap_at c.2.1) (overlap_at c.2.2)
  · intro h m
    obtain ⟨z,zi,zj⟩ := m a
    exact not_lt_of_ge h (zj.1.trans zi.2)

lemma packing_size (I : IDs) (g : ℕ) (h : ∀ u, (D.anchor u).card ≤ g)
    (el : ∀ v ∈ I, Eligible D v) (pk : Packed D I) :
    I.card ≤ (2 * (g+1))^2 := by
  have bound (v : ℕ) (u : Bool) : before (D.anchor u) (D.rect v u).lo < g+1 :=
    Nat.lt_succ_of_le ((card_le_card (filter_subset _ _)).trans (h u))
  let f := fun (v : ℕ) (u : Bool) =>
    (decide ((D.rect v u).lo ∈ D.anchor u),
     (⟨_,bound v u⟩ : Fin (g+1)))
  have inj : Set.InjOn f ↑I := by
    intro v hv w hw eq
    change f v = f w at eq
    have same (u : Bool) : left D v u = left D w u := by
      have e := congrFun eq u
      have num := congrArg (fun t => t.2.val) e
      have flag := congrArg Prod.fst e
      change before (D.anchor u) (D.rect v u).lo = before (D.anchor u) (D.rect w u).lo at num
      unfold left lower
      rw [num]
      by_cases m : (D.rect v u).lo ∈ D.anchor u
      · have m' : (D.rect w u).lo ∈ D.anchor u := of_decide_eq_true
          (flag.symm.trans (decide_eq_true m))
        rw [ite_eq_left m, ite_eq_left m']
      · have m' : (D.rect w u).lo ∉ D.anchor u := of_decide_eq_false
          (flag.symm.trans (decide_eq_false m))
        rw [ite_eq_right m, ite_eq_right m']
    by_contra ne
    apply pk _ hv _ hw ne
    apply meet_of_overlap
    exact fun u => ⟨(same u).trans_lt (size_pos (el _ hw) u),
      (same u).symm.trans_lt (size_pos (el _ hv) u)⟩
  have bd := card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) inj
  simpa [Fintype.card_fun] using bd

theorem rounding : GridFacts :=
  ⟨fun _ _ h => size_pos h, fun _ _ _ h => contact_of_meets h,
   fun _ _ _ h => meet_of_overlap h, fun _ _ _ _ ei ej c => side_test ei ej c,
   fun _ _ _ _ e => equal_endpoints e, fun _ I g h => packing_size I g h⟩

end PackingGrid
