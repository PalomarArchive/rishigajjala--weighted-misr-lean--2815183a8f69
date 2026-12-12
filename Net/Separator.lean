module

public import Net.Bands
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A weighted separator from an elimination order

Take a connected set of more than half the weight whose first vertex is
as late as possible. Delete that vertex and all its earlier neighbors.
Any surviving heavy connected set must meet the chosen set. The initial
part of their union up through the chosen vertex is connected, contradicting
either maximality or the deletion.
-/
open Classical Finset
noncomputable section
namespace Net

variable {S : Finset ℕ} {H E : Graph} {o : OrderKey} {j : ℕ → ℕ} {k : ℕ}

theorem Elim.separator (g : Elim S H o) (gw : Width S H o k)
    (w : ℕ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ D ⊆ S, D.card ≤ k+1 ∧
      ∀ C ⊆ S \ D, Connected H C → 2 * (∑ i ∈ C, w i) ≤ ∑ i ∈ S, w i := by
  let heavy (C : Finset ℕ) : Prop :=
    C ⊆ S ∧ Connected H C ∧ (∑ i ∈ S, w i) < 2 * ∑ i ∈ C, w i
  have first : ∀ C, heavy C → C.Nonempty := by
    rintro C ⟨_,_,hlt⟩
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero] at hlt
    exact hlt.not_ge (sum_nonneg hw)
  let starts := S.filter fun x =>
    ∃ C, heavy C ∧ x ∈ C ∧ ∀ y ∈ C, o x ≤ o y
  by_cases hn : starts.Nonempty
  · obtain ⟨x,hx,hlast⟩ := exists_max_image starts o hn
    obtain ⟨hxs,A,⟨ha,hca,hwa⟩,hxa,hmin⟩ := mem_filter.mp hx
    let D := insert x (earlier S H o x)
    have hd : D ⊆ S := insert_subset hxs (filter_subset _ _)
    refine ⟨D,hd,(card_insert_le _ _).trans (Nat.add_le_add_right (gw x hxs) 1),?_⟩
    intro B hb hcb
    have hbs := hb.trans (show S \ D ⊆ S from sdiff_subset)
    by_contra! hwb
    obtain ⟨y,hy,hmy⟩ := exists_min_image B o (first B ⟨hbs,hcb,hwb⟩)
    have hy' : y ∈ starts := mem_filter.mpr ⟨hbs hy,B,⟨hbs,hcb,hwb⟩,hy,hmy⟩
    have hyx := hlast y hy'
    have hxy : x ≠ y := by
      intro h
      exact (mem_sdiff.mp (hb hy)).2 (mem_insert.mpr (Or.inl h.symm))
    have inter : ¬Disjoint A B := by
      intro hd'
      have hsum := sum_mono_on hw (union_subset ha hbs)
      rw [sum_union hd'] at hsum
      linarith
    obtain ⟨v,hva,hvb⟩ := not_disjoint_iff.mp inter
    have hcc := hca.union hcb hva hvb
    have hcut := g.initial (fun z => o z ≤ o x) (union_subset ha hbs) hcc
      (fun _ _ _ _ _ u n => lt_of_le_of_lt u (lt_of_not_ge n))
    have hxx : x ∈ (A ∪ B).filter (fun z => o z ≤ o x) :=
      mem_filter.mpr ⟨mem_union_left _ hxa,le_rfl⟩
    have hyy : y ∈ (A ∪ B).filter (fun z => o z ≤ o x) :=
      mem_filter.mpr ⟨mem_union_right _ hy,hyx⟩
    obtain ⟨z,hz,hne,hxz⟩ := hcut.exists_neighbor g.symm hxx hyy hxy
    obtain ⟨hzu,hzle⟩ := mem_filter.mp hz
    have hzlt := lt_of_le_of_ne hzle (fun e => hne (g.inj e.symm))
    rcases mem_union.mp hzu with hza | hzb
    · exact hzlt.not_ge (hmin z hza)
    · exact (mem_sdiff.mp (hb hzb)).2 (mem_insert.mpr
        (Or.inr (mem_earlier.mpr ⟨hbs hzb,hxz,hzlt⟩)))
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    intro B hb hcb
    have hbs := hb.trans (show S \ ∅ ⊆ S from sdiff_subset)
    by_contra! hwb
    obtain ⟨y,hy,hmy⟩ := exists_min_image B o (first B ⟨hbs,hcb,hwb⟩)
    exact hn ⟨y,mem_filter.mpr ⟨hbs hy,B,⟨hbs,hcb,hwb⟩,hy,hmy⟩⟩

theorem Layered.separator (g : Layered S E H o j k)
    (w : ℕ → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ D ⊆ S, D.card ≤ (k+2) * (S.card.sqrt+1) ∧
      ∀ C ⊆ S \ D, Connected E C → 2 * (∑ i ∈ C, w i) ≤ ∑ i ∈ S, w i := by
  let q := S.card.sqrt+1
  have hq : 0 < q := Nat.succ_pos _
  obtain ⟨A,F,ha,unitCost,order,width,cover⟩ := g.bands (fun _ => 1) hq
  have ca : A.card ≤ q := by
    have h : q * A.card ≤ S.card := by
      simp only [sum_const,nsmul_eq_mul,mul_one] at unitCost
      exact_mod_cast unitCost
    have hlt : q*A.card < q*q := h.trans_lt (Nat.lt_succ_sqrt _)
    exact (Nat.lt_of_mul_lt_mul_left hlt).le
  have sub : S \ A ⊆ S := sdiff_subset
  obtain ⟨B,hb,cb,bal⟩ := order.separator width w (fun i hi => hw i (sub hi))
  refine ⟨A ∪ B,union_subset ha (hb.trans sub),?_,?_⟩
  · have c := card_union_le A B
    change (A ∪ B).card ≤ (k+2)*q
    rw [Nat.add_mul,Nat.mul_comm k]
    omega
  intro C hc hcc
  have hcs : C ⊆ (S \ A) \ B := by
    intro i hi
    have t := hc hi
    simp only [mem_sdiff,mem_union] at t ⊢
    tauto
  have hca := hcs.trans (show (S \ A) \ B ⊆ S \ A from sdiff_subset)
  exact (bal C hcs (hcc.mono (fun i hi l hl => cover i (hca hi) l (hca hl)))).trans
    (sum_mono_on hw sub)

end Net
