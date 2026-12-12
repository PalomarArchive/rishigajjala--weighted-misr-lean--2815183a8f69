module

public import Layer.Basic

@[expose] public section

/-! An equal key preserves the entire free-cell geometry of a tuple,
even though the labels filling its cavities may all change. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}

variable {pool : IDs} {R : Finset (Record b)} {r u : Record b} {m n : ℕ}

theorem key_slots (e : key D w r = key D w u) (k : Fin b) :
    SameBlock D (r.slot k) (u.slot k) := by
  intro a
  have eq : block D (r.slot k) a = block D (u.slot k) a :=
    congrFun (congrFun (congrArg Prod.fst e) k) a
  exact Prod.mk.inj eq

theorem key_ports (e : key D w r = key D w u) {a : ℕ} {d : Direction}
    (ha : r.incoming = some (a,d)) :
    ∃ a', u.incoming = some (a',d) ∧ SameBlock D a a' := by
  have p := congrArg (fun z : Key b => z.2.1) e
  simp only [key,ha,Option.map_some] at p
  cases h : u.incoming with
  | none => rw [h] at p; contradiction
  | some j =>
    obtain ⟨i,d'⟩ := j
    rw [h,Option.map_some] at p
    have h1 := Prod.mk.inj (Option.some.inj p)
    exact ⟨i,congrArg (fun z => some (i,z)) h1.2.symm,fun t => Prod.mk.inj (congrFun h1.1 t)⟩

theorem key_totals (e : key D w r = key D w u) (q : Bool) :
    total w q u.labels = total w q r.labels :=
  (congrFun (congrArg (fun z : Key b => z.2.2) e) q).symm

theorem key_transfer (e : key D w r = key D w u) (i : ℕ) (hi : i ∈ r.tuple) :
    ∃ j ∈ u.tuple, SameBlock D i j := by
  rcases mem_union.mp hi with v|v
  · obtain ⟨k,rfl⟩ := core_mem.mp v
    exact ⟨u.slot k,mem_union_left _ (core_mem.mpr ⟨k,rfl⟩),key_slots e k⟩
  · obtain ⟨d,hd⟩ := port_mem.mp v
    obtain ⟨j,hj,b⟩ := key_ports e hd
    exact ⟨j,mem_union_right _ (port_mem.mpr ⟨d,hj⟩),b⟩

theorem key_free (e : key D w r = key D w u) : Free D r.tuple = Free D u.tuple := by
  funext p
  apply propext
  constructor
  · intro hr j hj v
    obtain ⟨i,hi,b⟩ := key_transfer e.symm j hj
    exact hr _ hi ((block_congr b _).1 v)
  · intro hu i hi v
    obtain ⟨j,hj,b⟩ := key_transfer e i hi
    exact hu _ hj ((block_congr b _).1 v)

theorem key_cavity (e : key D w r = key D w u) :
    Cavity D r.tuple E ↔ Cavity D u.tuple E := by
  simp only [Cavity,Reach,key_free e]

theorem table_mem (hm : m ∈ (table D w pool R).pool) : look R m ∈ R :=
  look_mem (mem_range.mp hm)

theorem table_alt (hm : m ∈ (table D w pool R).pool)
    (v : (table D w pool R).Alternative m n) :
    key D w (look R m) = key D w (look R n) :=
  number_inj (mem_image_of_mem _ (table_mem hm)) (mem_image_of_mem _ (table_mem v.1)) v.2.symm

theorem table_valid (grid : ∀ a, (D.anchor a).card ≤ g)
    (el : ∀ i ∈ pool, Eligible D i) (rs : ∀ r ∈ R, r.valid D pool) :
    (table D w pool R).Valid g := by
  have get (m) (hm : m ∈ (table D w pool R).pool) := rs _ (table_mem hm)
  refine ⟨grid,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hm => (get _ hm).1
  · exact fun _ hm i hi => el _ ((get _ hm).1 hi)
  · exact fun _ hm => (get _ hm).2.1
  · exact fun _ hm k => (get _ hm).2.2.1 (core_mem.mpr ⟨k,rfl⟩)
  · exact fun _ hm => (get _ hm).2.2.2.1
  · exact fun _ hm _ v => key_slots (table_alt hm v)
  · exact fun _ hm _ v _ _ hp => key_ports (table_alt hm v) hp
  · exact fun _ hm _ v => key_totals (table_alt hm v)

theorem library_valid (a : A.OK) (prev : Cache) (s : State) (X : IDs) :
    (A.library prev s X).Valid A.g :=
  table_valid a.grid (eligible_of_in a (available_sub A s X)) fun _ hr => (mem_filter.mp hr).2

structure Assigned (R : Finset (Record b)) (F : Forest) (pick : Bag → Record b) : Prop where
  live : ∀ B ∈ F, pick B ∈ R
  core_eq : ∀ B ∈ F, core (pick B).slot = B.core
  port_eq : ∀ B ∈ F, (pick B).incoming = B.incoming

def address (R : Finset (Record b)) (pick : Bag → Record b) (B : Bag) :=
  number R (pick B)

theorem Assigned.realized {pick : Bag → Record b} (v : Assigned R F pick)
    (rs : ∀ r ∈ R, r.valid D pool) : Realized (table D w pool R) F (address R pick) := by
  have live (B) (hb : B ∈ F) : address R pick B ∈ (table D w pool R).pool :=
    mem_range.mpr (number_lt (v.live _ hb))
  have lookup (B) (hb : B ∈ F) : look R (address R pick B) = pick B :=
    look_number (v.live _ hb)
  refine ⟨live,?_,?_,?_⟩
  · intro B hb i
    change i ∈ B.core ↔ ∃ k, i = (look R (address R pick B)).slot k
    rw [lookup _ hb,←v.core_eq _ hb]
    exact core_mem
  · intro B hb
    change (look R (address R pick B)).incoming = _
    rw [lookup _ hb,v.port_eq _ hb]
  · intro B hb r alt i hi
    have good := rs _ (table_mem alt.1)
    rcases good.2.2.2.2 i hi with x|⟨E,e,m⟩
    · exact Or.inl (core_mem.mp x)
    have eq := table_alt (live _ hb) alt
    rw [lookup _ hb] at eq
    have p := (key_cavity eq).2 e
    rw [Record.tuple,v.core_eq _ hb,v.port_eq _ hb] at p
    exact Or.inr ⟨E,p,m⟩

end Layer
