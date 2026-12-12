module

public import Global.Model
public import Double.Geometry

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {A : Board} {B : Trial} {F U K : IDSet} {Q P : Box}
  {j r i : ℕ} {C : Finset Box} {Z : Coarse} {v : Value}

section Sums
variable {ι κ : Type} [DecidableEq κ] {I : Finset ι} {K : Finset κ} {T : ι → Finset κ} {f : κ → ℝ}

lemma union_le_total (hn : ∀ i ∈ I, ∀ x ∈ T i, 0 ≤ f x) :
    (∑ x ∈ I.biUnion T, f x) ≤ ∑ i ∈ I, ∑ x ∈ T i, f x := by
  apply group_sum (fun x i => x ∈ T i)
  · intro x hx
    obtain ⟨i,hi,g⟩ := mem_biUnion.mp hx
    exact hn i hi x g
  · exact fun _ hx => mem_biUnion.mp hx
  · intro i hi
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_filter] at hx
      exact hx.2
    · exact fun _ hx _ => hn _ hi _ hx

lemma sum_pieces (sub : ∀ i ∈ I, T i ⊆ K)
    (dis : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ T i, x ∈ T j → i = j)
    (hn : ∀ x ∈ K, 0 ≤ f x) :
    ∑ i ∈ I, ∑ x ∈ T i, f x ≤ ∑ x ∈ K, f x := by
  have hd : (I : Set ι).PairwiseDisjoint T := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun x hx hy => hne (dis i hi j hj x hx hy)
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hx
    exact sub i hi ht
  · exact fun _ hx _ => hn _ hx

lemma sum_union_le_total {R : Finset κ} (hn : ∀ x ∈ K, 0 ≤ f x) :
    ∑ x ∈ K ∪ R, f x ≤ (∑ x ∈ K, f x) + ∑ x ∈ R, f x := by
  have h : 0 ≤ ∑ x ∈ K ∩ R, f x :=
    sum_nonneg fun _ hx => hn _ (mem_inter.mp hx).1
  exact (le_add_of_nonneg_right h).trans sum_union_inter.le

end Sums

lemma Board.Valid.nn (h : A.Valid) (sub : F ⊆ A.labels) (i : ℕ) (hi : i ∈ F) :
    0 ≤ A.w i := (h.weights _ (sub hi)).le

lemma Board.Valid.profit (h : A.Valid) (sub : F ⊆ A.labels) :
    0 ≤ A.W F := sum_nonneg (h.nn sub)

lemma Board.Valid.monoW (h : A.Valid) (sub : F ⊆ A.labels) (le : U ⊆ F) :
    A.W U ≤ A.W F := sum_le_sum_of_subset_of_nonneg le (fun _ hx _ => h.nn sub _ hx)

lemma Board.valid_mass (h : A.Valid) (Q : Box) :
    0 ≤ A.cloud.mass Q :=
  sum_nonneg fun _ ha => h.mass _ (mem_filter.mp ha).1

lemma Board.Valid.total (h : A.Valid) (Q : Box) :
    A.cloud.mass Q ≤ A.cloud.total :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ => h.mass _ hx)

lemma Cloud.mono (C : Cloud) (hh : P.within Q) : C.inside P ⊆ C.inside Q := by
  intro u hu
  obtain ⟨ha,hp⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨ha,bhup hh hp⟩

lemma Board.Valid.mass_mono (h : A.Valid) (hh : P.within Q) :
    A.cloud.mass P ≤ A.cloud.mass Q :=
  sum_le_sum_of_subset_of_nonneg (A.cloud.mono hh)
    (fun _ hx _ => h.mass _ (mem_filter.mp hx).1)

lemma Board.Valid.pieces (h : A.Valid) (pieces : Pieces Q C) :
    ∑ P ∈ C, A.cloud.mass P ≤ A.cloud.mass Q := by
  apply sum_pieces (fun _ hp => A.cloud.mono (pieces.sub _ hp)) _
    (fun _ hx => h.mass _ (mem_filter.mp hx).1)
  intro P hp R hr u hu hv
  exact pieces.apart _ hp _ hr ⟨_,_,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

lemma Board.Packing.restrict (p : A.Packing F Q) (sub : U ⊆ F)
    (fit : ∀ i ∈ U, (A.rect i).within P) : A.Packing U P :=
  ⟨sub.trans p.sub,fit,fun _ hi _ hj => p.disjoint _ (sub hi) _ (sub hj)⟩

lemma Board.Packing.price (p : A.Packing F Q) (h : A.Valid) : A.W F ≤ A.cloud.mass Q := by
  refine (sum_le_sum fun i hi => h.cover i (p.sub hi)).trans ?_
  apply sum_pieces (T := fun i => A.cloud.inside (A.rect i))
    (fun i hi => A.cloud.mono (p.fit _ hi)) _ (fun _ hx => h.mass _ (mem_filter.mp hx).1)
  intro i hi k hk u hu hv
  exact p.disjoint _ hi _ hk ⟨_,_,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

lemma Board.Valid.slices (h : A.Valid) (sub : F ⊆ A.labels) (pieces : Pieces Q C) :
    ∑ P ∈ C, A.W (A.slice F P) ≤ A.W F := by
  apply sum_pieces (T := A.slice F) (fun _ _ => filter_subset _ _) _ (h.nn sub)
  intro P hp R hr i hi hj
  exact pieces.apart _ hp _ hr (meetUp (mem_filter.mp hi).2 (mem_filter.mp hj).2 (meetSelf _))

lemma Board.Valid.atom (h : A.Valid) (hi : i ∈ A.labels) :
    ∃ u ∈ A.cloud.atoms, (A.rect i).hit (A.cloud.x u) (A.cloud.y u) := by
  have pos := (h.weights _ hi).trans_le (h.cover _ hi)
  by_contra none
  have emp : A.cloud.inside (A.rect i) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun u hu => none ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  unfold Cloud.mass at pos
  simp [emp] at pos

lemma Board.Valid.probes (h : A.Valid) (hi : i ∈ A.labels) :
    Stab A.gridX (A.rect i).X ∧ Stab A.gridY (A.rect i).Y := by
  obtain ⟨u,hu,hp⟩ := h.atom hi
  exact ⟨⟨_,(h.coords _ hu).1,hp.1⟩,⟨_,(h.coords _ hu).2,hp.2⟩⟩

lemma Cloud.mass_turn (D : Cloud) (Q : Box) : D.turn.mass Q.turn = D.mass Q := by
  have h : D.turn.inside Q.turn = D.inside Q := by
    ext u
    unfold Cloud.inside
    rw [mem_filter,mem_filter]
    exact and_congr_right fun _ => and_comm
  rw [mass,h]
  rfl

lemma Board.Valid.transpose (h : A.Valid) : A.turn.Valid := by
  refine ⟨h.scales,h.weights,?_,⟨h.enclosing.2,h.enclosing.1⟩,h.mass,?_,?_⟩
  · intro i hi
    obtain ⟨f,g⟩ := h.input _ hi
    exact ⟨⟨f.2,f.1⟩,g.2,g.1⟩
  · exact fun u hu => ⟨(h.coords _ hu).2,(h.coords _ hu).1⟩
  · intro i hi
    exact (h.cover i hi).trans (Cloud.mass_turn A.cloud (A.rect i)).ge

lemma Trial.Valid.transpose (h : B.Valid A) : B.Valid A.turn :=
  ⟨h.range,h.positive,h.ordered,h.spread,h.interval,h.light⟩

lemma Board.Packing.transpose (p : A.Packing F Q) : A.turn.Packing F Q.turn := by
  refine ⟨p.sub,fun i hi => ⟨(p.fit i hi).2,(p.fit i hi).1⟩,?_⟩
  rintro i hi k hk ⟨x,y,ha,hb⟩
  exact p.disjoint i hi k hk ⟨y,x,⟨ha.2,ha.1⟩,hb.2,hb.1⟩

lemma Trial.price_sum (A : Board) (B : Trial) (j : ℕ) (F : IDSet) :
    A.W (B.current j F) + A.W (B.later j F) = A.W F :=
  sum_filter_add_sum_filter_not _ _ _

lemma Call.packing (c : Call A B F j r Q U) (p : A.Packing F A.outer) :
    A.Packing U Q := p.restrict c.labels c.fit

lemma Call.positive (c : Call A B F j r Q U) (ne : U.Nonempty) : 0 < j := by
  obtain ⟨i,hi⟩ := ne
  exact (c.pending i hi).1.trans_le (c.pending i hi).2

lemma Call.later (c : Call A B F j r Q U) (hi : i ∈ B.later j U) :
    B.left (j-1) i := by
  obtain ⟨hu,he⟩ := mem_filter.mp hi
  obtain ⟨a,b⟩ := c.pending _ hu
  exact ⟨a, Nat.le_sub_one_of_lt (lt_of_le_of_ne b he)⟩

end GridMW
