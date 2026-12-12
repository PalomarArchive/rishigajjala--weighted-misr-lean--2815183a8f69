module

public import Faces.Bounds

@[expose] public section

/-! A cavity is identified by a pair of obstacle endpoints. Its possible
diagonal neighbors occupy only cells incident to obstacle corners. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


def corners (D : Plane) (i : ℕ) : Finset Cell :=
  ({left D i false,right D i false} : Finset ℤ) ×ˢ
    ({left D i true,right D i true} : Finset ℤ)

theorem corner_mem (D : Plane) (i : ℕ) (p : Cell) :
    p ∈ corners D i ↔ Corner D i p := by
  simp only [corners,mem_product,mem_insert,mem_singleton]
  exact ⟨fun h => cases_axis false _ h.1 h.2, fun h => ⟨h false,h true⟩⟩

theorem card_pair_le {α : Type*} [DecidableEq α] (a b : α) :
    ({a,b} : Finset α).card ≤ 2 := by
  by_cases h : a = b <;> simp [h]

theorem corners_card (D : Plane) (i : ℕ) : (corners D i).card ≤ 4 := by
  rw [corners,card_product]
  exact Nat.mul_le_mul (card_pair_le ..) (card_pair_le ..)

def around (p : Cell) : Finset Cell :=
  ({p.1,p.1 - 1} : Finset ℤ) ×ˢ ({p.2,p.2 - 1} : Finset ℤ)

theorem around_card (p : Cell) : (around p).card ≤ 4 := by
  rw [around,card_product]
  exact Nat.mul_le_mul (card_pair_le ..) (card_pair_le ..)

theorem Incident.around (h : Incident p q) : p ∈ Faces.around q := by
  have a := h false
  have b := h true
  simp only [Faces.around,mem_product,mem_insert,mem_singleton,axis_false,axis_true] at *
  omega

theorem card_cover {α β : Type*} [DecidableEq β] {S : Finset α} {f : α → Finset β} {m : ℕ}
    (h : ∀ i ∈ S, (f i).card ≤ m) : (S.biUnion f).card ≤ S.card * m := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ S, m := sum_le_sum h
    _ = S.card * m := by simp

theorem Cavity.marked_size (hE : Cavity D I E) :
    ∃ P : Finset Cell, (∀ p, p ∈ P ↔ Marked D I E p) ∧ P.card ≤ 16 * I.card := by
  let S := I.biUnion (fun i => (corners D i).biUnion around)
  refine ⟨S.filter (Marked D I E),?_,?_⟩
  · intro p
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨hp,q,hq,h0,hn⟩ := h
    obtain ⟨i,hi,v,hc,hi'⟩ := hE.pinch hp hq hn h0
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨v,(corner_mem ..).2 hc,hi'.around⟩⟩
  · apply (card_filter_le _ _).trans
    rw [Nat.mul_comm]
    apply card_cover
    intro i hi
    exact (card_cover (fun p _ => around_card p)).trans (Nat.mul_le_mul_right _ (corners_card D i))

theorem Cavity.witness (hE : Cavity D I E) :
    ∃ i ∈ I, ∃ j ∈ I, E = {q | Reach D I (right D i false,right D j true) q} := by
  obtain ⟨p,hp,hmin⟩ := hE.minimize (fun p => p.1 + p.2)
  have out (a : Bool) : pair a (axis p a - 1) (axis p (!a)) ∉ E := by
    intro h
    have := hmin _ h
    cases a <;> simp [axis,pair] at this
  obtain ⟨i,hi,hx,_⟩ := hE.back hp false (out false)
  obtain ⟨j,hj,hy,_⟩ := hE.back hp true (out true)
  refine ⟨i,hi,j,hj,?_⟩
  rw [hx,hy]
  exact Set.ext (hE.mem_iff hp)

theorem sizeTheorem : SizeTheorem := by
  intro D I _ _
  let reg (z : ℕ × ℕ) := {q | Reach D I (right D z.1 false,right D z.2 true) q}
  let all := (I ×ˢ I).image reg
  refine ⟨⟨all.filter (Cavity D I),?_,?_⟩,fun _ h => ⟨h.finite,h.marked_size⟩⟩
  · intro E
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨i,hi,j,hj,e⟩ := h.witness
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,e.symm⟩
  · apply (card_filter_le _ _).trans
    apply card_image_le.trans
    rw [card_product,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)

end Faces
