module

public import Net.Protect

@[expose] public section

/-!
# Uniform protected deletion on ordered layered graphs

The independence hypothesis is needed for the original graph only.
-/
open Classical Finset
noncomputable section
namespace Net
variable {S P : Finset ℕ} {E H : Graph} {o : OrderKey} {j : ℕ → ℕ} {k q : ℕ}

/-- An ordinary vertex pays itself and those earlier neighbors of its
completion whose levels are close enough to be original neighbors. -/
def proxies (S : Finset ℕ) (H : Graph) (o : OrderKey) (j : ℕ → ℕ) (x : ℕ) :=
  insert x ((earlier S H o x).filter fun y => j y ≤ j x + 1 ∧ j x ≤ j y + 1)

theorem Layered.restore (g : Layered S E H o j k) (h : Independent E P)
    (symm : ∀ ⦃i l⦄, E i l → E l i)
    {Y : Finset ℕ} {r : ℕ → ℕ} {t : ℕ} (hr : Ranking (Near H j) (S \ Y) r t) :
    ∃ r', Ranking E (S \ charged (S \ P) (proxies S H o j) Y) r' (t+1) := by
  let U := S \ charged (S \ P) (proxies S H o j) Y
  let A := S \ Y
  have sub : U ⊆ S := sdiff_subset
  have unpaid : ∀ x ∈ U, x ∉ P → ∀ y ∈ Y, y ∉ proxies S H o j x := by
    intro x hx hxp y hy hv
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub hx,hxp⟩,y,hy,hv⟩)
  have inY : ∀ x ∈ U \ A, x ∈ Y := by
    intro x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    exact by_contra fun ny => hn (mem_sdiff.mpr ⟨sub hu,ny⟩)
  have inP : U \ A ⊆ P := by
    intro x hx
    exact by_contra fun nx => unpaid x (mem_sdiff.mp hx).1 nx x (inY x hx)
      (mem_insert_self _ _)
  have edge : ∀ x ∈ U, ∀ y ∈ U, E x y → Near H j x y := by
    intro x hx y hy e
    obtain ⟨a,b⟩ := g.diff x (sub hx) y (sub hy) e
    exact ⟨g.cover x (sub hx) y (sub hy) e,by omega,by omega⟩
  have early : ∀ x ∈ U \ A, ∀ y ∈ U ∩ A, E x y → y ∈ earlier S H o x := by
    intro x hx y hy e
    have xs : x ∈ S := sub (mem_sdiff.mp hx).1
    have ys : y ∈ S := sub (mem_inter.mp hy).1
    have ne : x ≠ y := fun eq =>
      (mem_sdiff.mp hx).2 (eq.symm ▸ (mem_inter.mp hy).2)
    have yp : y ∉ P := fun hyp => h x (inP hx) y hyp ne e
    refine mem_earlier.mpr ⟨ys,g.cover x xs y ys e,?_⟩
    by_contra! bad
    have hlt := lt_of_le_of_ne bad (fun eq => ne (g.inj eq))
    exact unpaid y (mem_inter.mp hy).1 yp x (inY x hx)
      (mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_earlier.mpr ⟨xs,g.cover y ys x xs (symm e),hlt⟩,
          g.diff x xs y ys e⟩)))
  refine ⟨_,hr.restore (U := U) symm
    (fun x hx y hy => h x (inP hx) y (inP hy)) edge ?_⟩
  intro x hx y hy z hz e f hne
  have xs := sub (mem_sdiff.mp hx).1
  obtain ⟨a,b⟩ := g.diff x xs y (sub (mem_inter.mp hy).1) e
  obtain ⟨c,d⟩ := g.diff x xs z (sub (mem_inter.mp hz).1) f
  exact ⟨g.clique x xs y (early x hx y hy e) z (early x hx z hz f) hne,by omega,by omega⟩

def height (k q : ℕ) := (q * (q * (2*k) + 1)) ^ (q * (2*k)) + 1

theorem Layered.protected_delete (g : Layered S E H o j k) (h : Independent E P)
    (symm : ∀ ⦃i l⦄, E i l → E l i)
    (w : ℕ → ℝ) (hw : ∀ x ∈ S \ P, 0 ≤ w x) (hq : 0 < q) :
    ∃ D ⊆ S \ P, (q : ℝ) * (∑ i ∈ D, w i) ≤
        (2 * ((3*k+1 : ℕ) : ℝ)) * ∑ i ∈ S \ P, w i ∧
      ∃ r, Ranking E (S \ D) r (height k q) := by
  let K := proxies S H o j
  have hk : ∀ i ∈ S \ P, (K i).card ≤ 3*k+1 := by
    intro i hi
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (g.close_count (mem_sdiff.mp hi).1) 1)
  obtain ⟨Y,_,cost,r,rank⟩ := g.pairs.delete (charge (S \ P) K w)
    (fun v _ => charge_nonneg hw K v) hq
  refine ⟨charged (S \ P) K Y,filter_subset _ _,?_,g.restore h symm rank⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (charged_cost hw K Y) (Nat.cast_nonneg q)).trans
    (cost.trans (mul_le_mul_of_nonneg_left (charge_total hw hk S) (by norm_num)))

theorem choose_parameter (k : ℕ) (σ : ℝ) (hs : 0 < σ) :
    ∃ q : ℕ, 0 < q ∧ 2 * ((3*k+1 : ℕ) : ℝ) ≤ (q : ℝ)*σ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * ((3*k+1 : ℕ) : ℝ) / σ)
  exact ⟨n+1,Nat.succ_pos _,((div_lt_iff₀ hs).mp hn).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hs.le)⟩

theorem Layered.sigma (g : Layered S E H o j k) (h : Independent E P)
    (symm : ∀ ⦃i l⦄, E i l → E l i)
    (w : ℕ → ℝ) (hw : ∀ x ∈ S \ P, 0 ≤ w x)
    {σ : ℝ} (hq : 0 < q) (hs : 2 * ((3*k+1 : ℕ) : ℝ) ≤ (q : ℝ)*σ) :
    ∃ D ⊆ S \ P, (∑ i ∈ D, w i) ≤ σ * ∑ i ∈ S \ P, w i ∧
      ∃ r, Ranking E (S \ D) r (height k q) := by
  obtain ⟨D,hd,cost,rank⟩ := g.protected_delete h symm w hw hq
  refine ⟨D,hd,?_,rank⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hq)
  rw [← mul_assoc]
  exact cost.trans (mul_le_mul_of_nonneg_right hs (sum_nonneg hw))

end Net
