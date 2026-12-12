module

public import Faces.Promote

@[expose] public section

/-! Inductive forest certificate. Its incoming port is external to the
cover, and no descendant can use that port without naming it. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {X Y : IDs} {u v : Option Side} {t h l : ℕ} {F H : Forest} {B C : Bag}

theorem port_mem : i ∈ port u ↔ ∃ d, u = some (i,d) := by
  cases u with
  | none => simp [port]
  | some x => obtain ⟨j,d⟩ := x; simp [port,eq_comm]

theorem Safe.disjoint (s : Safe D I u) : Disjoint I (port u) := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨d,e⟩ := port_mem.mp h
  exact (s _ _ e).1 hi

structure Built (D : Plane) (X : IDs) (u : Option Side) (t h : ℕ) (F : Forest) : Prop where
  sep : Disjoint X (port u)
  covers : ∀ i, i ∈ X ↔ ∃ B ∈ F, i ∈ B.core
  unique : ∀ B ∈ F, ∀ C ∈ F, ∀ i ∈ B.core, i ∈ C.core → B = C
  body : ∀ B ∈ F, B.core.Nonempty ∧ B.core.card ≤ bagBound t ∧
    B.tier < h ∧ B.tuple ⊆ X ∪ port u ∧ Safe D B.core B.incoming
  contacts : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → B.tier ≤ C.tier →
    ∀ i ∈ B.core, ∀ j ∈ C.core, Contact D i j →
      B.tier < C.tier ∧ j ∈ port B.incoming
  cavities : ∀ E, Cavity D (X ∪ port u) E ↔ ∃ B ∈ F, Cavity D B.tuple E
  frame : ∀ B ∈ F, ∀ E, Cavity D B.tuple E → ∀ i ∈ X ∪ port u, Borders D i E → i ∈ B.tuple
  separated : ∀ B ∈ F, ∀ C ∈ F, ∀ E G, Cavity D B.tuple E → Cavity D C.tuple G →
    ∀ p ∈ E, ∀ q ∈ G, Near p q → B = C
  ports : ∀ B ∈ F, ∀ C ∈ F, ∀ i ∈ C.core, i ∈ port B.incoming → B.tier < C.tier
  boundary : ∀ B ∈ F, ∀ i ∈ B.core, ∀ j ∈ port u, Contact D i j → j ∈ port B.incoming

theorem Built.from_empty (D : Plane) (t h : ℕ) : Built D ∅ none t h ∅ := by
  constructor
  all_goals simp [port]
  intro E e
  exact (not_nonempty_empty (e.obstacles))

theorem Built.singleton (X : IDs) (u : Option Side) (n : X.Nonempty)
    (s : Safe D X u) (cap : X.card ≤ bagBound t) :
    Built D X u t (h+1) {⟨X,u,h⟩} := by
  constructor
  · exact s.disjoint
  · simp
  · simp
  · intro B hb
    rw [mem_singleton] at hb
    subst B
    exact ⟨n,cap,Nat.lt_succ_self _,Subset.rfl,s⟩
  · intro B hb C hc ne
    exact (ne ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm)).elim
  · simp [Bag.tuple]
  · intro B hb _ _ i hi _
    rw [mem_singleton] at hb
    subst B
    exact hi
  · intro B hb C hc _ _ _ _ _ _ _ _ _
    exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm
  · intro B hb C hc i hi h
    rw [mem_singleton] at hb hc
    subst B C
    exact (disjoint_left.mp s.disjoint hi h).elim
  · intro B hb _ _ _ hi _
    rw [mem_singleton] at hb
    subst B
    exact hi

theorem Built.valid (b : Built D X none t t F) : Valid D X t F := by
  have e : X ∪ port none = X := union_empty _
  refine ⟨b.covers,b.unique,?_,?_,?_,?_,b.separated,?_⟩
  · intro B hb
    have h := b.body B hb
    rw [e] at h
    exact h
  · intro B hb C hc ne le i hi j hj c
    have q := b.contacts _ hb _ hc ne le _ hi _ hj c
    exact ⟨q.1,port_mem.mp q.2⟩
  · simpa only [e] using b.cavities
  · simpa only [e] using b.frame
  · intro B hb a d ha C hc m
    exact b.ports B hb C hc a m (port_mem.mpr ⟨d,ha⟩)

theorem Built.in_core (b : Built D X u t h F) (hb : B ∈ F) (hi : i ∈ B.core) : i ∈ X :=
  (b.covers i).2 ⟨B,hb,hi⟩

theorem Built.in_port (b : Built D X u t h F) (hb : B ∈ F) (hi : i ∈ port B.incoming) :
    i ∈ X ∪ port u := (b.body _ hb).2.2.2.1 (mem_union_right _ hi)

theorem Built.old (b : Built D X u t h F) (hb : B ∈ F) (e : Cavity D B.tuple E) :
    Cavity D (X ∪ port u) E := (b.cavities E).2 ⟨B,hb,e⟩

structure Attaches (D : Plane) (X : IDs) (u : Option Side) (F : Forest)
    (Y : IDs) (v : Option Side) (l : ℕ) : Prop where
  disjoint : Disjoint (X ∪ port u) Y
  parent : port v ⊆ X
  touches : ∀ i ∈ Y, ∀ j ∈ X ∪ port u, Contact D i j → j ∈ port v
  height : ∀ C ∈ F, ∀ j ∈ C.core, j ∈ port v → l ≤ C.tier

theorem Attaches.split (a : Attaches D X u F Y v l) :
    Split D (X ∪ port u) (Y ∪ port v) :=
  Split.at_port a.disjoint (a.parent.trans subset_union_left) (port_card _)
    (fun i hi n j hj c => n (a.touches j hj i hi (contact_symm c)))

theorem Attaches.cross (a : Attaches D X u F Y v l)
    (x : Built D X u t h F) (y : Built D Y v t l H)
    (hb : B ∈ H) (hc : C ∈ F) (hi : i ∈ B.core) (hj : j ∈ C.core)
    (c : Contact D i j) : B.tier < C.tier ∧ j ∈ port B.incoming := by
  have hv := a.touches _ (y.in_core hb hi) _ (mem_union_left _ (x.in_core hc hj)) c
  exact ⟨(y.body _ hb).2.2.1.trans_le (a.height _ hc _ hj hv),y.boundary _ hb _ hi _ hv c⟩

end Faces
