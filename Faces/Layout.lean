module

public import Faces.Reach

@[expose] public section

/-! From an exposed structure to the layout used by representative selection. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {b g t : ℕ} {A : Table b} {F : Forest} {rep : Bag → ℕ} {B C : Bag} {u v : ℕ}

theorem Valid.only_port (vf : Valid D I t F) (hb : B ∈ F) (hc : C ∈ F) (ne : B ≠ C)
    (e : Cavity D B.tuple E) (hj : j ∈ C.core) (hf : Borders D j E) :
    B.tier < C.tier ∧ ∃ d, B.incoming = some (j,d) := by
  have ht := vf.frame _ hb _ e _ ((vf.covers j).2 ⟨C,hc,hj⟩) hf
  have hp : j ∈ port B.incoming := (mem_union.mp ht).resolve_left fun h =>
    ne (vf.unique _ hb _ hc _ h hj)
  cases eq : B.incoming with
  | none => rw [eq] at hp; exact (notMem_empty _ hp).elim
  | some a =>
    obtain ⟨a,d⟩ := a
    rw [eq] at hp
    have h : j = a := mem_singleton.mp hp
    subst a
    exact ⟨vf.ports _ hb _ d eq _ hc hj,d,rfl⟩

theorem Realized.locate (hr : Realized A F rep) (va : A.Valid g)
    (hb : B ∈ F) (hu : A.Alternative (rep B) u) (hi : i ∈ A.labels u)
    (hp : InBlock A.plane i p) :
    (∃ k, i = A.slot u k ∧ A.slot (rep B) k ∈ B.core ∧ InBlock A.plane (A.slot (rep B) k) p) ∨
    ∃ E, Cavity A.plane B.tuple E ∧ p ∈ E := by
  rcases hr.placement B hb u hu i hi with ⟨k,rfl⟩|⟨E,e,h⟩
  · exact Or.inl ⟨k,rfl,(hr.core B hb _).2 ⟨k,rfl⟩,
      (block_congr (va.slots _ (hr.pool B hb) u hu k) p).2 hp⟩
  · exact Or.inr ⟨E,e,h _ hp⟩

theorem realized_contact (va : A.Valid g) (vf : Valid A.plane I t F)
    (hr : Realized A F rep) (hb : B ∈ F) (hc : C ∈ F)
    (ne : B ≠ C) (le : B.tier ≤ C.tier)
    (hu : A.Alternative (rep B) u) (hv : A.Alternative (rep C) v)
    (hi : i ∈ A.labels u) (hj : j ∈ A.labels v) (h : Contact A.plane i j) :
    B.tier < C.tier ∧ ∃ k d, j = A.slot v k ∧
      A.incoming (rep B) = some (A.slot (rep C) k,d) := by
  obtain ⟨x,hx,y,hy,hn⟩ := touch_of_contact (va.eligible _ hu.1 _ hi)
    (va.eligible _ hv.1 _ hj) h
  rw [hr.incoming _ hb]
  rcases hr.locate va hb hu hi hx with ⟨k,_,hk,vx⟩|⟨E,e,ex⟩ <;>
    rcases hr.locate va hc hv hj hy with ⟨l,eq,hl,vy⟩|⟨G,f,gy⟩
  · obtain ⟨lt,d,hd⟩ := vf.contacts _ hb _ hc ne le _ hk _ hl
      (contact_of_near vx vy hn.symm)
    exact ⟨lt,l,d,eq,hd⟩
  · have lt := (vf.only_port hc hb ne.symm f hk ⟨y,gy,x,vx,hn.symm⟩).1
    exact (not_lt.mpr le lt).elim
  · obtain ⟨lt,d,hd⟩ := vf.only_port hb hc ne e hl ⟨x,ex,y,vy,hn⟩
    exact ⟨lt,l,d,eq,hd⟩
  · exact (ne (vf.separated _ hb _ hc _ _ e f _ ex _ gy hn.symm)).elim

theorem Realized.inj (hr : Realized A F rep) (vf : Valid A.plane I t F) :
    Set.InjOn rep ↑F := by
  intro B hb C hc he
  obtain ⟨i,hi⟩ := (vf.body B hb).1
  apply vf.unique _ hb _ hc i hi
  obtain ⟨k,hk⟩ := (hr.core B hb i).1 hi
  exact (hr.core C hc i).2 ⟨k,by rw [← he,hk]⟩

theorem layoutTheorem : LayoutTheorem := by
  intro b A g I t F rep va _ _ vf hr
  let get (i : ℕ) (hi : i ∈ F.image rep) := (mem_image.mp hi).choose
  have get_spec (i : ℕ) (hi : i ∈ F.image rep) : get i hi ∈ F ∧ rep (get i hi) = i :=
    (mem_image.mp hi).choose_spec
  let tier (i : ℕ) := if h : i ∈ F.image rep then (get i h).tier else 0
  have ht (B : Bag) (hb : B ∈ F) : tier (rep B) = B.tier := by
    have hm : rep B ∈ F.image rep := mem_image_of_mem _ hb
    have eq : get (rep B) hm = B :=
      hr.inj vf (get_spec _ hm).1 hb (get_spec _ hm).2
    dsimp only [tier]
    rw [dite_eq_left hm,eq]
  refine ⟨tier,?_,?_,?_⟩
  · exact image_subset_iff.mpr hr.pool
  · intro i hi
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hi
    rw [ht _ hb]
    exact (vf.body _ hb).2.2.1
  · intro i hi j hj ne le
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hj
    rw [ht _ hb,ht _ hc] at le ⊢
    exact fun _ hu _ hv _ hx _ hy h =>
      realized_contact va vf hr hb hc (fun he => ne (congrArg rep he)) le hu hv hx hy h

end Faces
