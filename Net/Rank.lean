module

public import Net.Levels
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A deterministic weighted treedepth deletion

When every earlier neighborhood is a clique of size at most w, a fraction
w / q of the total weight suffices to reduce the rank bound to q^w.
We use one induction on the width across all levels simultaneously.
-/
open Classical Finset
noncomputable section
namespace Net
variable {S C D : Finset ℕ} {H E : Graph} {o : OrderKey}
  {j r : ℕ → ℕ} {b q w t k : ℕ}

theorem Ranking.mono (h : Ranking H S r t) (hc : C ⊆ S)
    (he : ∀ x ∈ C, ∀ y ∈ C, E x y → H x y) : Ranking E C r t :=
  ⟨fun i hi => h.1 i (hc hi), fun U hu hn conn =>
    h.2 U (hu.trans hc) hn (conn.mono fun x hx y hy => he x (hu hx) y (hu hy))⟩

theorem Ranking.enlarge (h : Ranking H S r t) (hu : t ≤ q) : Ranking H S r q :=
  ⟨fun i hi => (h.1 i hi).trans_le hu, h.2⟩

private theorem interleave_lt {u v m n : ℕ} (h : u < v) (hm : m < t) :
    u*t + m < v*t + n := by
  have hmul : (u+1)*t ≤ v*t := Nat.mul_le_mul_right t h
  rw [Nat.succ_mul] at hmul
  omega

theorem Greedy.join (g : Greedy S H o j) (a : Elim S H o) (sub : C ⊆ S)
    (hr : Ranking (fun x y => H x y ∧ j x = j y) C r t)
    (hq : 0 < q)
    (band : ∀ x ∈ C, ∀ y ∈ C, H x y → (j x + b) / q = (j y + b) / q) :
    Ranking H C (fun x => (j x + b) % q * t + r x) (q*t) := by
  constructor
  · intro i hi
    simpa only [Nat.add_zero] using
      (interleave_lt (n := 0) (Nat.mod_lt (j i + b) hq) (hr.1 i hi))
  intro U hu hn conn
  obtain ⟨v,hv,hm⟩ := exists_min_image U j hn
  let M := U.filter (j · = j v)
  have hmc : M ⊆ C := (filter_subset _ _).trans hu
  have hmn : M.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨x,hx,minx⟩ := hr.2 M hmc hmn (g.bottom a (hu.trans sub) conn _ hm)
  obtain ⟨hxu,hxj⟩ := mem_filter.mp hx
  refine ⟨x,hxu,?_⟩
  intro y hy hne
  by_cases he : j y = j v
  · dsimp only
    rw [hxj,he]
    exact Nat.add_lt_add_left (minx y (mem_filter.mpr ⟨hy,he⟩) hne) _
  have hh : (j x + b) / q = (j y + b) / q := by
    have h := conn (fun i => (j i+b)/q = (j y+b)/q)
      (fun i hi l hl e => by rw [band i (hu hi) l (hu hl) e]) x hxu y hy
    exact h.mpr rfl
  have hlt : (j x+b)%q < (j y+b)%q := by
    have hx' := Nat.div_add_mod (j x+b) q
    have hy' := Nat.div_add_mod (j y+b) q
    rw [hh] at hx'
    have hyj := hm y hy
    omega
  exact interleave_lt hlt (hr.1 x (hmc hx))

private theorem Elim.empty_width (g : Elim S H o) (bw : Width S H o 0) :
    Ranking H S (fun _ => 0) 1 := by
  refine ⟨fun _ _ => Nat.zero_lt_one,?_⟩
  intro C hc hn conn
  obtain ⟨x,hx,xm⟩ := exists_max_image C o hn
  refine ⟨x,hx,?_⟩
  intro y hy hne
  obtain ⟨z,hz,hnz,hxz⟩ := conn.exists_neighbor g.symm hx hy hne.symm
  have hz' : z ∈ earlier S H o x := mem_earlier.mpr
    ⟨hc hz,hxz,lt_of_le_of_ne (xm z hz) (fun e => hnz (g.inj e.symm))⟩
  exact ((Nat.not_lt_of_ge (bw x (hc hx))) (card_pos.mpr ⟨z,hz'⟩)).elim

theorem Elim.delete (g : Elim S H o) (bw : Width S H o w)
    (a : ℕ → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (hq : 0 < q) :
    ∃ D ⊆ S, (q : ℝ) * (∑ i ∈ D, a i) ≤ (w : ℝ) * ∑ i ∈ S, a i ∧
      ∃ r, Ranking H (S \ D) r (q^w) := by
  induction w generalizing H with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,fun _ => 0,by simpa using g.empty_width bw⟩
  | succ w ih =>
    obtain ⟨j,hj⟩ := g.levels
    obtain ⟨A,ha',ca,r,hr⟩ := ih (g.within j) (hj.drop bw)
    obtain ⟨b,B,hb,cb,step⟩ := cheap_band S j a hq
    refine ⟨A ∪ B,union_subset ha' hb,?_,fun i => (j i+b)%q*q^w + r i,?_⟩
    · have hq' : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
      apply le_trans (mul_le_mul_of_nonneg_left (sum_union_bound ha ha') hq')
      rw [mul_add,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add ca cb
    · have subA : S \ (A ∪ B) ⊆ S \ A := sdiff_subset_sdiff (Subset.refl _) (subset_union_left)
      have subB : S \ (A ∪ B) ⊆ S \ B := sdiff_subset_sdiff (Subset.refl _) (subset_union_right)
      have sub : S \ (A ∪ B) ⊆ S := sdiff_subset
      rw [pow_succ']
      refine hj.join (b := b) g sub (hr.mono subA (fun _ _ _ _ e => e)) hq ?_
      intro x hx y hy e
      obtain ⟨h1,h2⟩ := hj.diff g (sub hx) (sub hy) e
      exact step x (subB hx) y (subB hy) h1 h2

/-- A deletion on a graph admitting an order with bounded earlier
neighborhoods at each level. -/
theorem Layered.delete (g : Layered S E H o j k)
    (a : ℕ → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (hq : 0 < q) :
    ∃ D ⊆ S, (q : ℝ) * (∑ i ∈ D, a i) ≤ 2 * ∑ i ∈ S, a i ∧
      ∃ r, Ranking E (S \ D) r ((q*(q*k+1))^(q*k)) := by
  obtain ⟨A,F,hA,cA,fg,fw,cover⟩ := g.bands a hq
  have sub : S \ A ⊆ S := sdiff_subset
  have hmul : 0 < q*(q*k+1) := Nat.mul_pos hq (Nat.succ_pos _)
  obtain ⟨B,hB,cB,r,hr⟩ := fg.delete fw a (fun i hi => ha i (sub hi)) hmul
  refine ⟨A ∪ B,union_subset hA (hB.trans sub),?_,r,?_⟩
  · have qnn : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
    have ms : ∑ i ∈ S \ A, a i ≤ ∑ i ∈ S, a i := sum_mono_on ha sub
    have mult : (0 : ℝ) < (q*k+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hB' : (q : ℝ) * (∑ i ∈ B, a i) ≤ ∑ i ∈ S, a i := by
      apply le_of_mul_le_mul_left _ mult
      rw [← mul_assoc,mul_comm _ (q : ℝ),← Nat.cast_mul]
      refine cB.trans ?_
      exact mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _)) ms
        (sum_nonneg fun i hi => ha i (sub hi)) mult.le
    apply le_trans (mul_le_mul_of_nonneg_left (sum_union_bound ha hA) qnn)
    rw [mul_add,two_mul]
    exact add_le_add cA hB'
  · have inc : S \ (A ∪ B) ⊆ (S \ A) \ B := by
      intro i hi
      simp only [mem_sdiff,mem_union] at hi ⊢
      tauto
    have ha' := inc.trans (show (S \ A) \ B ⊆ S \ A from sdiff_subset)
    exact hr.mono inc fun x hx y hy => cover x (ha' hx) y (ha' hy)

end Net
