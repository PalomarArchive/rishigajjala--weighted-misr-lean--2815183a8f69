module

public import Net.Bands

@[expose] public section

/-!
# Lowering the width by one

Assign a vertex level zero when it has no earlier neighbor. Otherwise use
one plus the smallest earlier-neighbor level. The clique condition keeps
adjacent levels within one. Restriction to a single level reduces the
earlier-neighbor bound by one.
-/
open Classical Finset
noncomputable section
namespace Net
variable {S : Finset ℕ} {H : Graph} {o : OrderKey} {j : ℕ → ℕ} {w : ℕ}

structure Greedy (S : Finset ℕ) (H : Graph) (o : OrderKey) (j : ℕ → ℕ) : Prop where
  step : ∀ x ∈ S, ∀ y ∈ earlier S H o x, j y ≤ j x ∧ j x ≤ j y + 1
  lower : ∀ x ∈ S, (earlier S H o x).Nonempty →
    ∃ y ∈ earlier S H o x, j y < j x

theorem Greedy.diff (h : Greedy S H o j) (g : Elim S H o)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (e : H x y) :
    j x ≤ j y + 1 ∧ j y ≤ j x + 1 := by
  rcases lt_trichotomy (o y) (o x) with lt | he | gt
  · obtain ⟨h1,h2⟩ := h.step x hx y (mem_earlier.mpr ⟨hy,e,lt⟩)
    omega
  · rw [g.inj he]
    omega
  obtain ⟨h1,h2⟩ := h.step y hy x (mem_earlier.mpr ⟨hx,g.symm e,gt⟩)
  omega

private theorem choose_level (g : Elim S H o) {x} (hx : x ∈ S)
    (f : ℕ → ℕ) (hf : Greedy (S.erase x) H o f) :
    ∃ n, (∀ y ∈ earlier S H o x, f y ≤ n ∧ n ≤ f y + 1) ∧
      ((earlier S H o x).Nonempty → ∃ y ∈ earlier S H o x, f y < n) := by
  by_cases hn : (earlier S H o x).Nonempty
  · obtain ⟨y,hy,hmin⟩ := exists_min_image _ f hn
    refine ⟨f y + 1,?_,fun _ => ⟨y,hy,by omega⟩⟩
    intro z hz
    refine ⟨?_,Nat.add_le_add_right (hmin z hz) _⟩
    by_cases he : z = y
    · subst z
      omega
    have inside : ∀ u ∈ earlier S H o x, u ∈ S.erase x := by
      intro u hu
      obtain ⟨hu',_,huo⟩ := mem_earlier.mp hu
      exact mem_erase.mpr ⟨fun e => huo.ne (congrArg o e),hu'⟩
    exact (hf.diff (g.restrict (erase_subset _ _)) (inside z hz) (inside y hy)
      (g.clique x hx z hz y hy he)).1
  exact ⟨0,fun y hy => (hn ⟨y,hy⟩).elim,fun h' => (hn h').elim⟩

theorem Elim.levels (g : Elim S H o) : ∃ j, Greedy S H o j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hmax⟩ := exists_max_image S o hn
      have sub : S.erase x ⊆ S := erase_subset _ _
      obtain ⟨f,hf⟩ := ih _ (erase_ssubset hx) (g.restrict sub)
      obtain ⟨n,hstep,hlower⟩ := choose_level g hx f hf
      let j := fun v => if v = x then n else f v
      have hxj : j x = n := ite_eq_left rfl
      have hj : ∀ u ∈ S, ∀ v ∈ earlier S H o u, j v = f v := by
        intro u hu v hv
        have hlt := lt_of_lt_of_le (mem_earlier.mp hv).2.2 (hmax u hu)
        exact ite_eq_right fun e => hlt.ne (congrArg o e)
      have hear : ∀ u ∈ S, earlier S H o u = earlier (S.erase x) H o u := by
        intro u hu
        ext v
        simp only [mem_earlier,mem_erase]
        have lt := hmax u hu
        exact ⟨fun h => ⟨⟨fun e => (lt_of_lt_of_le h.2.2 lt).ne (congrArg o e),
          h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
      refine ⟨j,?_,?_⟩
      · intro u hu v hv
        rw [hj u hu v hv]
        by_cases e : u = x
        · subst u
          rw [hxj]
          exact hstep v hv
        rw [show j u = f u from ite_eq_right e]
        exact hf.step u (mem_erase.mpr ⟨e,hu⟩) v ((hear u hu) ▸ hv)
      · intro u hu hne
        by_cases e : u = x
        · subst u
          obtain ⟨v,hv,hl⟩ := hlower hne
          exact ⟨v,hv,by rw [hj x hu v hv,hxj]; exact hl⟩
        rw [hear u hu] at hne
        obtain ⟨v,hv,hl⟩ := hf.lower u (mem_erase.mpr ⟨e,hu⟩) hne
        rw [← hear u hu] at hv
        exact ⟨v,hv,by rw [hj u hu v hv,show j u = f u from ite_eq_right e]; exact hl⟩
    · refine ⟨fun _ => 0,?_,?_⟩ <;> intro u hu <;> exact (hn ⟨u,hu⟩).elim

theorem Greedy.drop (g : Greedy S H o j) (bound : Width S H o (w+1)) :
    Width S (fun x y => H x y ∧ j x = j y) o w := by
  intro x hx
  let T := earlier S (fun u v => H u v ∧ j u = j v) o x
  have sub : T ⊆ earlier S H o x := by
    intro y hy
    obtain ⟨hy',⟨h1,_⟩,h2⟩ := mem_earlier.mp hy
    exact mem_earlier.mpr ⟨hy',h1,h2⟩
  by_cases hn : (earlier S H o x).Nonempty
  · obtain ⟨y,hy,hlt⟩ := g.lower x hx hn
    have hne : y ∉ T := fun h => hlt.ne (mem_earlier.mp h).2.1.2.symm
    exact Nat.le_of_lt_succ <| lt_of_lt_of_le
      (card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨y,hy,hne⟩)) (bound x hx)
  · have h := card_le_card sub
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at h
    exact h.trans (Nat.zero_le _)

theorem Greedy.bottom (g : Greedy S H o j) (a : Elim S H o)
    {C : Finset ℕ} (hc : C ⊆ S) (conn : Connected H C)
    (m : ℕ) (bot : ∀ v ∈ C, m ≤ j v) :
    Connected (fun x y => H x y ∧ j x = j y) (C.filter (j · = m)) := by
  have h := a.initial (j · = m) hc conn (by
    intro u hu v hv huv hmu hmv
    rcases lt_trichotomy (o u) (o v) with lt | he | gt
    · exact lt
    · exact (hmv (a.inj he ▸ hmu)).elim
    · have hstep := (g.step u (hc hu) v (mem_earlier.mpr ⟨hc hv,huv,gt⟩)).1
      have hbot := bot v hv
      omega)
  exact h.mono fun u hu v hv huv =>
    ⟨huv,(mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩

end Net
