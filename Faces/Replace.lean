module

public import Faces.Layer

@[expose] public section

/-! An actual child state stores one permitted original occupant at each
marked cell. Pairwise compatibility is enough to combine arbitrary fillings. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {s : State} {t : ℕ} {F : Forest} {B C : Bag}

def occupant (D : Plane) (I : IDs) (p : Cell) : Option ℕ :=
  if h : ∃ i ∈ I, InBlock D i p then some h.choose else none

def childState (D : Plane) (I : IDs) (B : Bag) (E : Set Cell) : State :=
  ⟨B.tuple,E,occupant D I⟩

theorem occupant_eq (hp : Packed D I) (hi : i ∈ I) (hv : InBlock D i p) :
    occupant D I p = some i := by
  unfold occupant
  split_ifs with h
  · exact congrArg some (packed_unique hp h.choose_spec.1 hi h.choose_spec.2 hv)
  · exact (h ⟨i,hi,hv⟩).elim

theorem occupant_mem (h : occupant D I p = some i) : i ∈ I := by
  unfold occupant at h
  split_ifs at h with he
  · exact (Option.some.inj h) ▸ he.choose_spec.1

theorem child_original (hel : ∀ i ∈ I, Eligible D i) (hp : Packed D I)
    (hi : i ∈ I) (hv : Inside D i E) (hB : B.tuple ⊆ I)
    (hE : Cavity D B.tuple E) : (childState D I B E).Allows D i := by
  refine ⟨hel i hi,hv,?_,fun p hb _ => occupant_eq hp hi hb⟩
  intro j hj
  apply hp i hi j (hB hj)
  rintro rfl
  obtain ⟨p,hp⟩ := block_exists (hel i hi)
  exact hE.free (hv _ hp) _ hj hp

theorem child_forced (h : (childState D I B E).Allows D i) (hv : InBlock D i p)
    (f : Free D B.tuple q) (he : q ∉ E) (hn : Near p q) : i ∈ I :=
  occupant_mem (h.2.2.2 _ hv ⟨h.2.1 _ hv,q,f,he,hn⟩)

theorem child_avoids (hs : s.Valid D t) (hI : ∀ i ∈ I, s.Allows D i)
    (hB : B.tuple ⊆ layer D I) (hE : Cavity D (layer D I) E)
    (h : (childState D I B E).Allows D i) (hv : InBlock D i p)
    (hq : q ∉ s.region) (hn : Near p q) : False := by
  have hq' := hs.exterior hI hq
  have hi := child_forced h hv
    ((exterior_free hq').mono (hB.trans (layer_subset D I))) (fun e =>
      hE.not_exterior e (exterior_mono hq' (layer_subset D I))) hn
  have il : i ∈ layer D I := mem_filter.mpr ⟨hi,q,hq',p,hv,hn⟩
  exact hE.free (h.2.1 _ hv) i il hv

theorem child_fit (hs : s.Valid D t) (hI : ∀ i ∈ I, s.Allows D i)
    (vf : Valid D (layer D I) t F) (hB : B ∈ F) (e : Cavity D B.tuple E)
    (h : (childState D I B E).Allows D i) :
    s.Allows D i ∧ ∀ j ∈ layer D I, ¬ Meets D i j := by
  have hE := (vf.cavities E).2 ⟨B,hB,e⟩
  have hb := (vf.body B hB).2.2.2.1
  have avoid := fun {x y : Cell} => child_avoids (p := x) (q := y) hs hI hb hE h
  refine ⟨⟨h.1,fun x hx => (layer_strict hs hI hE).1 (h.2.1 x hx),?_,?_⟩,?_⟩
  · intro j hj hm
    have hj' : Eligible D j := by
      rcases hs with rfl|⟨hel,_⟩
      · exact (notMem_empty _ hj).elim
      exact hel _ hj
    obtain ⟨x,hx,y,hy,hn⟩ := touch_of_contact h.1 hj' (contact_of_meets hm)
    exact avoid hx (hs.occupied_outside hj hy) hn.symm
  · rintro x hx ⟨_,y,_,h0,hn⟩
    exact (avoid hx h0 hn).elim
  · intro j hj hm
    obtain ⟨x,hx,ht⟩ := touch_of_contact h.1 (hI _ (layer_subset _ _ hj)).1
      (contact_of_meets hm)
    exact h.2.2.1 j (vf.frame _ hB _ e _ hj ⟨x,h.2.1 _ hx,ht⟩) hm

theorem child_siblings (hp : Packed D I) (vf : Valid D (layer D I) t F)
    (hB : B ∈ F) (hC : C ∈ F) (e : Cavity D B.tuple E) (f : Cavity D C.tuple G)
    (ne : E ≠ G) (h : (childState D I B E).Allows D i)
    (k : (childState D I C G).Allows D j) : ¬ Meets D i j := by
  intro hm
  obtain ⟨x,hx,y,hy,hn⟩ := touch_of_contact h.1 k.1 (contact_of_meets hm)
  have hE := (vf.cavities E).2 ⟨B,hB,e⟩
  have hG := (vf.cavities G).2 ⟨C,hC,f⟩
  have ex : x ∈ E := h.2.1 _ hx
  have gy : y ∈ G := k.2.1 _ hy
  have il := child_forced h hx ((hG.free gy).mono (vf.body _ hB).2.2.2.1)
    (fun ey => ne (hE.eq hG ey gy)) hn.symm
  have jl := child_forced k hy ((hE.free ex).mono (vf.body _ hC).2.2.2.1)
    (fun gx => ne (hE.eq hG ex gx)) hn
  apply hp i il j jl _ hm
  rintro rfl
  exact ne (hE.eq hG ex (k.2.1 _ hx))

theorem port_card (u : Option (ℕ × Direction)) : (port u).card ≤ 1 := by
  cases u <;> simp [port]

theorem replacementTheorem : ReplacementTheorem := by
  intro D I s t F hs hI hp vf
  have hel : ∀ i ∈ I, Eligible D i := fun i hi => (hI i hi).1
  refine ⟨childState D I,layer_exposed _ _,layer_nonempty hel,?_,?_,?_,?_,?_⟩
  · exact fun _ hi n => layer_covered hel hp hi n
  · intro B hb E e
    have sub := (vf.body _ hb).2.2.2.1
    have bI := sub.trans (layer_subset D I)
    have card : B.tuple.card ≤ bagBound t + 1 :=
      (card_union_le _ _).trans (Nat.add_le_add (vf.body _ hb).2.1 (port_card B.incoming))
    exact ⟨Or.inr ⟨fun i hi => hel i (bI hi),packed_mono hp bI,
      (layer_exposed _ _).mono sub,card,e⟩,rfl,rfl,
      layer_strict hs hI ((vf.cavities E).2 ⟨B,hb,e⟩)⟩
  · exact fun B hb E e i hi hv => child_original hel hp hi hv
      ((vf.body _ hb).2.2.2.1.trans (layer_subset D I)) e
  · exact fun _ hb _ e _ h => child_fit hs hI vf hb e h
  · exact fun _ hb _ hc _ _ e f ne _ _ h k => child_siblings hp vf hb hc e f ne h k

end Faces
