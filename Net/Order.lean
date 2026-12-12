module

public import Net.Graph
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Ordered completions

All arguments on the abstract graph will use the same order. Removing a
latest vertex preserves connectivity on the remaining vertices of a
connected set. This also works for an initial part of a connected set.
-/
open Classical Finset
noncomputable section
namespace Net

abbrev Key := Lex (ℕ × ℕ)
abbrev OrderKey := ℕ → Key

def earlier (S : Finset ℕ) (H : Graph) (o : OrderKey) (v : ℕ) :=
  S.filter fun u => H v u ∧ o u < o v

structure Elim (S : Finset ℕ) (H : Graph) (o : OrderKey) : Prop where
  inj : Function.Injective o
  symm : ∀ ⦃x y⦄, H x y → H y x
  clique : ∀ x ∈ S, ∀ y ∈ earlier S H o x, ∀ z ∈ earlier S H o x, y ≠ z → H y z

def Width (S : Finset ℕ) (H : Graph) (o : OrderKey) (w : ℕ) : Prop :=
  ∀ x ∈ S, (earlier S H o x).card ≤ w

/-- A completion with a bounded number of earlier neighbors on each level.
The bound on level differences is only required of original graph edges. -/
structure Layered (S : Finset ℕ) (E H : Graph) (o : OrderKey) (j : ℕ → ℕ)
    (k : ℕ) : Prop extends Elim S H o where
  cover : ∀ x ∈ S, ∀ y ∈ S, E x y → H x y
  diff : ∀ x ∈ S, ∀ y ∈ S, E x y → j x ≤ j y + 1 ∧ j y ≤ j x + 1
  width : ∀ x ∈ S, ∀ n, ((earlier S H o x).filter (j · = n)).card ≤ k

variable {S T C U : Finset ℕ} {E H : Graph} {o : OrderKey} {x y z : ℕ}

@[simp] theorem mem_earlier : y ∈ earlier S H o x ↔ y ∈ S ∧ H x y ∧ o y < o x :=
  mem_filter

theorem Connected.mono (hc : Connected E C)
    (h : ∀ x ∈ C, ∀ y ∈ C, E x y → H x y) : Connected H C :=
  fun f hf => hc f fun i hi j hj hij => hf i hi j hj (h i hi j hj hij)

theorem Connected.union (h : Connected E S) (h' : Connected E T)
    (hx : x ∈ S) (hx' : x ∈ T) : Connected E (S ∪ T) := by
  intro f hf
  have hs := h f (fun i hi j hj => hf i (mem_union_left T hi) j (mem_union_left T hj))
  have ht := h' f (fun i hi j hj => hf i (mem_union_right S hi) j (mem_union_right S hj))
  have allc : ∀ u ∈ S ∪ T, f u ↔ f x := by
    intro u hu
    rcases mem_union.mp hu with hu | hu
    · exact hs u hu x hx
    · exact ht u hu x hx'
  exact fun i hi j hj => (allc i hi).trans (allc j hj).symm

theorem Connected.exists_neighbor (h : Connected E S)
    (hs : ∀ ⦃i j⦄, E i j → E j i) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ z ∈ S, x ≠ z ∧ E x z := by
  by_contra hn
  have hf : ∀ i ∈ S, ∀ j ∈ S, E i j → (i = x ↔ j = x) := by
    intro i hi j hj hij
    constructor
    · rintro rfl
      exact (show i = j from by_contra fun h' => hn ⟨j, hj, h', hij⟩).symm
    · rintro rfl
      exact (show j = i from by_contra fun h' => hn ⟨i, hi, h', hs hij⟩).symm
  exact hne ((h (· = x) hf x hx y hy).mp rfl).symm

theorem Elim.restrict (g : Elim S H o) (h : T ⊆ S) : Elim T H o := by
  refine ⟨g.inj, g.symm, ?_⟩
  intro x hx y hy z hz
  have sub : earlier T H o x ⊆ earlier S H o x := filter_subset_filter _ h
  exact g.clique x (h hx) y (sub hy) z (sub hz)

theorem Elim.within (g : Elim S H o) (p : ℕ → ℕ) :
    Elim S (fun x y => H x y ∧ p x = p y) o := by
  refine ⟨g.inj, fun _ _ h => ⟨g.symm h.1, h.2.symm⟩, ?_⟩
  intro x hx y hy z hz hne
  simp only [mem_earlier] at hy hz
  exact ⟨g.clique x hx y (mem_earlier.mpr ⟨hy.1, hy.2.1.1, hy.2.2⟩)
    z (mem_earlier.mpr ⟨hz.1, hz.2.1.1, hz.2.2⟩) hne, hy.2.1.2.symm.trans hz.2.1.2⟩

theorem Elim.erase (g : Elim S H o) (h : C ⊆ S) (hc : Connected H C)
    (hx : x ∈ C) (htop : ∀ u ∈ C, H x u → o u ≤ o x) : Connected H (C.erase x) := by
  intro f hf i hi j hj
  let F : ℕ → Prop := fun v =>
    if v = x then ∃ u ∈ C.erase x, H x u ∧ f u else f v
  have transfer : ∀ u ∈ C.erase x, F u ↔ f u :=
    fun u hu => ite_eq_right (mem_erase.mp hu).1 |>.to_iff
  have neig : ∀ u ∈ C.erase x, H x u → (F x ↔ F u) := by
    intro u hu hxu
    have ear : ∀ v ∈ C.erase x, H x v → v ∈ earlier S H o x := by
      intro v hv hxv
      obtain ⟨hne,hv'⟩ := mem_erase.mp hv
      exact mem_earlier.mpr ⟨h hv', hxv, lt_of_le_of_ne (htop v hv' hxv) (fun e => hne (g.inj e))⟩
    rw [transfer u hu]
    simp only [F, ↓reduceIte]
    constructor
    · rintro ⟨v,hv,hxv,fv⟩
      by_cases he : v = u
      · exact he ▸ fv
      exact (hf v hv u hu (g.clique x (h hx) v (ear v hv hxv) u (ear u hu hxu) he)).mp fv
    · exact fun fu => ⟨u,hu,hxu,fu⟩
  have hf' : ∀ u ∈ C, ∀ v ∈ C, H u v → (F u ↔ F v) := by
    intro u hu v hv huv
    by_cases ux : u = x
    · subst u
      by_cases vx : v = x
      · exact vx ▸ Iff.rfl
      exact neig v (mem_erase.mpr ⟨vx,hv⟩) huv
    by_cases vx : v = x
    · subst v
      exact (neig u (mem_erase.mpr ⟨ux,hu⟩) (g.symm huv)).symm
    have hu' := mem_erase.mpr ⟨ux,hu⟩
    have hv' := mem_erase.mpr ⟨vx,hv⟩
    exact (transfer _ hu').trans ((hf _ hu' _ hv' huv).trans (transfer _ hv').symm)
  exact (transfer i hi).symm.trans ((hc F hf' i (mem_erase.mp hi).2 j
    (mem_erase.mp hj).2).trans (transfer j hj))

/-- The surviving predicate need only be downward closed along edges. -/
theorem Elim.initial (g : Elim S H o) (p : ℕ → Prop) [DecidablePred p]
    (h : C ⊆ S) (hc : Connected H C)
    (hp : ∀ u ∈ C, ∀ v ∈ C, H u v → p u → ¬ p v → o u < o v) :
    Connected H (C.filter p) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hn : (C.filter (fun x => ¬ p x)).Nonempty
    · obtain ⟨x,hx,ht⟩ := exists_max_image _ o hn
      obtain ⟨hx',hpx⟩ := mem_filter.mp hx
      have he : Connected H (C.erase x) := by
        apply g.erase h hc hx'
        intro v hv hxv
        by_cases hpv : p v
        · exact (hp v hv x hx' (g.symm hxv) hpv hpx).le
        exact ht v (mem_filter.mpr ⟨hv,hpv⟩)
      have sub : C.erase x ⊆ C := erase_subset _ _
      have heq : (C.erase x).filter p = C.filter p := by
        ext i
        simp only [mem_filter,mem_erase]
        exact ⟨fun hi => ⟨hi.1.2,hi.2⟩, fun hi =>
          ⟨⟨fun e => hpx (e ▸ hi.2),hi.1⟩,hi.2⟩⟩
      rw [← heq]
      exact ih _ (erase_ssubset hx') (sub.trans h) he
        (fun u hu v hv => hp u (sub hu) v (sub hv))
    · have he : C.filter p = C := filter_true_of_mem fun u hu =>
        by_contra fun hpu => hn ⟨u,mem_filter.mpr ⟨hu,hpu⟩⟩
      rwa [he]

end Net
