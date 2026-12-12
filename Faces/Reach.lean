module

public import Faces.Cells

@[expose] public section

/-! Side components, connectivity within blocks, and the exterior. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}


theorem Free.mono (h : Free D I p) (hj : J ⊆ I) : Free D J p :=
  fun i hi => h i (hj hi)

theorem free_union : Free D (I ∪ J) p ↔ Free D I p ∧ Free D J p := by
  constructor
  · intro h
    exact ⟨h.mono subset_union_left,h.mono subset_union_right⟩
  · rintro ⟨a,b⟩ i hi
    exact (mem_union.mp hi).elim (a i) (b i)

theorem occupied (h : ¬ Free D I p) : ∃ i ∈ I, InBlock D i p := by
  unfold Free at h
  push Not at h
  exact h

theorem home_free (D : Plane) (I : IDs) : Free D I home := by
  intro i _ h
  have a := (h false).1
  change left D i false ≤ -3 at a
  unfold left lower at a
  split_ifs at a <;> omega

theorem Reach.refl (D : Plane) (I : IDs) (p : Cell) : Reach D I p p :=
  fun _ _ => Iff.rfl

theorem Reach.symm (h : Reach D I p q) : Reach D I q p :=
  fun f hf => (h f hf).symm

theorem Reach.trans (h : Reach D I p q) (k : Reach D I q r) : Reach D I p r :=
  fun f hf => (h f hf).trans (k f hf)

theorem Reach.eq_of_constant {α : Sort*} (h : Reach D I p q) (f : Cell → α)
    (h0 : ∀ x y, Free D I x → Free D I y → Step x y → f x = f y) :
    f p = f q := by
  exact (h (fun z => f p = f z) (fun x y hx hy s => by rw [h0 x y hx hy s])).mp rfl

theorem Reach.mono (h : Reach D I p q) (hj : J ⊆ I) : Reach D J p q :=
  fun f hf => h f fun _ _ hx hy => hf _ _ (hx.mono hj) (hy.mono hj)

theorem Reach.free (h : Reach D I p q) (hx : Free D I p) : Free D I q :=
  (h _ fun _ _ a b _ => ⟨fun _ => b, fun _ => a⟩).mp hx

theorem step_reach (hx : Free D I p) (hy : Free D I q) (s : Step p q) :
    Reach D I p q := fun _ hf => hf _ _ hx hy s

theorem exterior_home (D : Plane) (I : IDs) : home ∈ Exterior D I :=
  Reach.refl D I home

theorem exterior_free (h : p ∈ Exterior D I) : Free D I p :=
  Reach.free h (home_free _ _)

theorem exterior_mono (h : p ∈ Exterior D I) (hj : J ⊆ I) : p ∈ Exterior D J :=
  Reach.mono h hj

theorem exterior_step (h : p ∈ Exterior D I) (s : Step p q) (hq : Free D I q) :
    q ∈ Exterior D I := Reach.trans h (step_reach (exterior_free h) hq s)

theorem Cavity.nonempty (hE : Cavity D I E) : E.Nonempty := by
  obtain ⟨_,x,_,rfl⟩ := hE
  exact ⟨x,Reach.refl _ _ _⟩

theorem Cavity.free (hE : Cavity D I E) (hp : p ∈ E) : Free D I p := by
  obtain ⟨_,x,hx,rfl⟩ := hE
  exact Reach.free hp hx

theorem Cavity.mem_iff (hE : Cavity D I E) (hp : p ∈ E) (q : Cell) :
    q ∈ E ↔ Reach D I p q := by
  obtain ⟨_,x,_,rfl⟩ := hE
  exact ⟨Reach.trans (Reach.symm hp),Reach.trans hp⟩

theorem Cavity.eq (hE : Cavity D I E) (hG : Cavity D I G) (hp : p ∈ E) (hq : p ∈ G) :
    E = G := Set.ext fun z => (hE.mem_iff hp z).trans (hG.mem_iff hq z).symm

theorem Cavity.not_exterior (hE : Cavity D I E) (hp : p ∈ E) : p ∉ Exterior D I :=
  fun h => hE.1 ((hE.mem_iff hp _).2 (Reach.symm h))

theorem Cavity.step (hE : Cavity D I E) (hp : p ∈ E) (s : Step p q)
    (hq : Free D I q) : q ∈ E := (hE.mem_iff hp _).2 (step_reach (hE.free hp) hq s)

theorem cavity_of_not_exterior (h : Free D I p) (h0 : p ∉ Exterior D I) :
    Cavity D I {q | Reach D I p q} :=
  ⟨fun hp => h0 (Reach.symm hp),p,h,rfl⟩

theorem cavity_exists (h : Free D I p) (h0 : p ∉ Exterior D I) :
    ∃ E, Cavity D I E ∧ p ∈ E := ⟨_,cavity_of_not_exterior h h0,Reach.refl _ _ _⟩

theorem Exposed.mono (h : Exposed D I) (hj : J ⊆ I) : Exposed D J := by
  intro i hi
  obtain ⟨p,hp,ht⟩ := h i (hj hi)
  exact ⟨p,exterior_mono hp hj,ht⟩

/-- An invariant of consecutive integer steps is constant on any segment. -/
theorem segment_eq {α : Sort*} (f : ℤ → α) {x y : ℤ}
    (h : ∀ z, min x y ≤ z → z < max x y → f z = f (z+1)) : f x = f y := by
  have inc : ∀ (a b : ℤ), a ≤ b →
      (∀ z, a ≤ z → z < b → f z = f (z+1)) → f a = f b := by
    intro a b hab
    induction b, hab using Int.leInduction with
    | base => exact fun _ => rfl
    | succ b h ih =>
      intro k
      exact (ih fun z hz lt => k z hz (by omega)).trans (k b h (by omega))
  rcases le_total x y with hxy|hyx
  · exact inc x y hxy fun z hz lt => h z (by omega) (by omega)
  · exact (inc y x hyx fun z hz lt => h z (by omega) (by omega)).symm

theorem segment_iff (f : ℤ → Prop) {x y : ℤ}
    (h : ∀ z, min x y ≤ z → z < max x y → (f z ↔ f (z+1))) : f x ↔ f y :=
  (segment_eq f fun z hz lt => propext (h z hz lt)).to_iff

theorem step_segment (a : Bool) (x y v : ℤ)
    (h : ∀ z, min x y ≤ z → z ≤ max x y → Free D I (pair a z v)) :
    Reach D I (pair a x v) (pair a y v) :=
  fun f hf => segment_iff (fun u => f (pair a u v)) fun z hz lt =>
    hf _ _ (h z hz lt.le) (h (z+1) (by omega) (by omega)) (step_pair ..)

theorem box_connected {α : Sort*} (f : Cell → α)
    (h : ∀ x y, Step x y →
      (∀ a, min (axis p a) (axis q a) ≤ axis x a ∧ axis x a ≤ max (axis p a) (axis q a)) →
      (∀ a, min (axis p a) (axis q a) ≤ axis y a ∧ axis y a ≤ max (axis p a) (axis q a)) →
      f x = f y) : f p = f q := by
  apply Eq.trans (b := f (q.1,p.2))
  · apply segment_eq (fun x => f (x,p.2)) (x := p.1) (y := q.1)
    intro z hz lt
    apply h _ _ (step_pair false z _)
    all_goals intro a; cases a <;> simp only [axis_false,axis_true,pair_false] <;> omega
  · apply segment_eq (fun y => f (q.1,y)) (x := p.2) (y := q.2)
    intro z hz lt
    apply h _ _ (step_pair true z _)
    all_goals intro a; cases a <;> simp only [axis_false,axis_true,pair_true] <;> omega

theorem block_connected {α : Sort*} (hp : InBlock D i p) (hq : InBlock D i q)
    (f : Cell → α) (h : ∀ x y, InBlock D i x → InBlock D i y → Step x y → f x = f y) :
    f p = f q := by
  have inside (x : Cell)
      (hx : ∀ a, min (axis p a) (axis q a) ≤ axis x a ∧ axis x a ≤ max (axis p a) (axis q a)) :
      InBlock D i x := fun a => ⟨(le_min (hp a).1 (hq a).1).trans (hx a).1,
        (hx a).2.trans_lt (max_lt (hp a).2 (hq a).2)⟩
  exact box_connected f fun x y s hx hy => h x y (inside x hx) (inside y hy) s

theorem block_reach (hp : InBlock D i p) (hq : InBlock D i q)
    (h : ∀ x, InBlock D i x → Free D I x) : Reach D I p q :=
  fun f hf => (block_connected hp hq f
    fun x y hx hy s => propext (hf x y (h x hx) (h y hy) s)).to_iff

theorem free_of_packed (hp : Packed D I) (hi : i ∈ I) (hj : J ⊆ I) (hn : i ∉ J)
    (hb : InBlock D i p) : Free D J p := by
  intro j h hq
  exact hn ((packed_unique hp hi (hj h) hb hq).symm ▸ h)

theorem Cavity.block (hE : Cavity D I E) (hp : p ∈ E) (hb : InBlock D i p)
    (h : ∀ x, InBlock D i x → Free D I x) : Inside D i E :=
  fun _ hq => (hE.mem_iff hp _).2 (block_reach hb hq h)

/-- No proper nonempty grid region is closed under every side step. -/
theorem grid_induction (f : Cell → Prop) (hf : ∀ x y, Step x y → f x → f y)
    (hx : f p) (q : Cell) : f q := by
  have eq : f p = f q := box_connected f fun x y s _ _ =>
    propext ⟨hf x y s,hf y x s.symm⟩
  exact eq ▸ hx

end Faces
