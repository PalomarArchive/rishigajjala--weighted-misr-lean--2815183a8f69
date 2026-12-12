module

public import Inner.Input

@[expose] public section

/-!
# The comparison supplied by a reserved partition

Only one facing wall is needed for each pair of horizontally separated
reserved boxes. We retain the right-wall certificate of the left box.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.Inner.Task

structure Comparison (t : Task) (H : IDSet) (C : Finset Box) : Prop where
  heavy : ∀ i ∈ H, t.ord i
  apart : t.A.apart H
  present : H.Nonempty
  pieces : Pieces t.Q C
  publicBox : ∀ P ∈ C, t.pub P
  avoids : ∀ P ∈ C, ∀ i ∈ H, ¬ (t.A.rect i).meets P
  right : ∀ P ∈ C, P.X.hi ∈ t.Z.ax ∨
    ∃ i ∈ H, (t.A.rect i).X.lo = P.X.hi ∧ P.Y.within (t.A.rect i).Y

def plan (t : Task) (H : IDSet) (C : Finset Box) :=
  H.image t.label ∪ C.image t.place

variable {t : Task} {H F : IDSet} {C : Finset Box} {i n : ℕ} {P : Box}

lemma of_reserved (sub : F ⊆ t.A.labels) (apart : t.A.apart F)
    (inside : ∀ i ∈ F, (t.A.rect i).within t.Q)
    (live : (t.B.current t.j F).Nonempty) (parts : Pieces t.Q C)
    (cert : ∀ P ∈ C, Reserved (t.Z.problem t.A t.B t.j t.Q F) P) :
    t.Comparison (t.B.current t.j F) C := by
  refine ⟨?_,?_,live,parts,?_,fun _ p => (cert _ p).avoids,fun _ p => (cert _ p).walls.right⟩
  · intro i m
    obtain ⟨u,e⟩ := mem_filter.mp m
    exact ⟨sub u,e,inside _ u⟩
  · exact fun _ u _ v => apart _ (mem_filter.mp u).1 _ (mem_filter.mp v).1
  · intro P p
    have r := cert P p
    exact ⟨r.fit,r.grid,r.band,r.anchors⟩

lemma Comparison.labels (c : t.Comparison H C) : H ⊆ t.A.labels :=
  fun i m => (c.heavy i m).1

lemma Comparison.grid (c : t.Comparison H C) (p : P ∈ C) : t.A.grid P :=
  (c.publicBox _ p).2.1

lemma Comparison.ordinary (c : t.Comparison H C) (m : i ∈ H) :
    t.label i ∈ t.ordinary :=
  mem_ord.mpr ⟨i,c.heavy _ m,rfl⟩

lemma Comparison.protected (c : t.Comparison H C) (p : P ∈ C) : t.place P ∈ t.prot :=
  mem_prot.mpr ⟨P,c.publicBox _ p,rfl⟩

lemma Comparison.only_ordinary (c : t.Comparison H C) (m : i ∈ H) : t.label i ∉ t.prot := by
  intro o
  obtain ⟨P,g,e⟩ := mem_prot.mp o
  exact distinct (c.labels m) g.2.1 e.symm

lemma Comparison.sub (c : t.Comparison H C) : t.plan H C ⊆ t.all := by
  refine union_subset ?_ ?_
  · intro n m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact mem_union_left _ (c.ordinary hi)
  · intro n m
    obtain ⟨P,hp,rfl⟩ := mem_image.mp m
    exact mem_union_right _ (c.protected hp)

lemma Comparison.packed (c : t.Comparison H C) : PackingGrid.Packed t.plane (t.plan H C) := by
  intro n hn k hk ne meet
  have hit := (same t n k).mpr meet
  apply ne
  rcases mem_union.mp hn with m|m <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp m <;>
    rcases mem_union.mp hk with z|z <;> obtain ⟨j,hj,rfl⟩ := mem_image.mp z
  · rw [label_rect (c.labels hi),label_rect (c.labels hj)] at hit
    exact congrArg t.label (c.apart _ hi _ hj hit)
  · rw [label_rect (c.labels hi),place_rect (c.grid hj)] at hit
    exact (c.avoids _ hj _ hi hit).elim
  · rw [place_rect (c.grid hi),label_rect (c.labels hj)] at hit
    exact (c.avoids _ hi _ hj (Sweep.meet_symm hit)).elim
  · rw [place_rect (c.grid hi),place_rect (c.grid hj)] at hit
    exact congrArg t.place (c.pieces.apart _ hi _ hj hit)

lemma Comparison.only_places (c : t.Comparison H C) (m : n ∈ t.plan H C ∩ t.prot) :
    ∃ P ∈ C, t.place P = n := by
  obtain ⟨p,q⟩ := mem_inter.mp m
  rcases mem_union.mp p with o|r
  · obtain ⟨i,h,rfl⟩ := mem_image.mp o
    exact (c.only_ordinary h q).elim
  · exact mem_image.mp r

lemma Comparison.label_inj (c : t.Comparison H C) : Set.InjOn t.label ↑H := by
  intro i hi j hj eq
  have e := congrArg t.decode eq
  rw [read_label (c.labels hi),read_label (c.labels hj)] at e
  exact Sum.inl.inj e

lemma Comparison.place_inj (c : t.Comparison H C) : Set.InjOn t.place ↑C := by
  intro P p R r eq
  have e := congrArg t.decode eq
  rw [read_place (c.grid p),read_place (c.grid r)] at e
  exact Sum.inr.inj e

lemma Comparison.split (c : t.Comparison H C) (f : ℕ → ℝ) :
    ∑ n ∈ t.plan H C, f n =
      (∑ i ∈ H, f (t.label i)) + ∑ P ∈ C, f (t.place P) := by
  have d : Disjoint (H.image t.label) (C.image t.place) := by
    refine disjoint_left.mpr ?_
    intro n a b
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    obtain ⟨P,p,e⟩ := mem_image.mp b
    exact distinct (c.labels h) (c.grid p) e.symm
  rw [plan,sum_union d,sum_image c.label_inj,sum_image c.place_inj]

lemma Comparison.total (c : t.Comparison H C) :
    t.total (t.plan H C) = t.A.W H + ∑ P ∈ C, t.A.W (t.old P) := by
  rw [Task.total,c.split]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl (fun i h => ?_)
    rw [value,label_payload (c.labels h),Board.W,sum_singleton]
  · refine sum_congr rfl (fun P p => ?_)
    rw [value,place_payload (c.grid p)]

lemma Comparison.afford (c : t.Comparison H C) (v : t.Valid) :
    t.B.lower t.j ≤ t.A.W H := by
  obtain ⟨i,m⟩ := c.present
  obtain ⟨a,e,_⟩ := c.heavy _ m
  have l : t.B.lower t.j ≤ t.A.w i := e ▸ (v.b.interval _ a (e.symm ▸ v.pos)).1
  exact l.trans (single_le_sum (v.h.nn c.labels) m)

end GridMW.Inner.Task
