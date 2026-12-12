module

public import Inner.Candidates

@[expose] public section

/-!
# Feasibility and profit bounds for every candidate

All entries can be expanded independently. The packing price bound on
the enclosing small box gives a uniform integer bound for both kinds.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.Inner.Task

variable {t : Task} {n : ℕ} {I : IDSet}

lemma fit (m : n ∈ t.all) : (t.rect n).within t.Q := by
  rcases mem_all.mp m with ⟨i,h,rfl⟩|⟨P,h,rfl⟩
  · rw [label_rect h.1]
    exact h.2.2
  · rw [place_rect h.2.1]
    exact h.1

lemma Valid.payload_ok (v : t.Valid) (m : n ∈ t.all) :
    Legal t.A t.B t.j (t.rect n) (t.payload n) := by
  rcases mem_all.mp m with ⟨i,h,rfl⟩|⟨P,h,rfl⟩
  · rw [label_rect h.1,label_payload h.1]
    refine ⟨⟨singleton_subset_iff.mpr h.1,?_,?_⟩,?_⟩
    · exact fun _ k => (mem_singleton.mp k).symm ▸ brefl _
    · exact fun _ k _ l _ => (mem_singleton.mp k).trans (mem_singleton.mp l).symm
    · intro x k
      rw [mem_singleton] at k
      subst x
      exact ⟨h.2.1.symm ▸ v.pos,h.2.1.le⟩
  · rw [place_rect h.2.1,place_payload h.2.1]
    have l := (v.stored P h.2.1 (btrans h.1 v.outer)).raise
    rw [Nat.sub_add_cancel v.pos] at l
    exact l

lemma Valid.expand_ok (v : t.Valid) (s : I ⊆ t.all) (p : PackingGrid.Packed t.plane I) :
    Legal t.A t.B t.j t.Q (t.expand I) ∧ t.A.W (t.expand I) = t.total I := by
  refine substitute (b := t.rect) (fun _ m => fit (s m)) ?_
    (fun _ m => v.payload_ok (s m))
  intro i a j b m
  exact Classical.byContradiction fun ne => p _ a _ b ne ((same t i j).mp m)

lemma Valid.grid (v : t.Valid) (a : Bool) : (t.plane.anchor a).card ≤ t.A.scale.g := by
  cases a
  · exact v.z.sizeX
  · exact v.z.sizeY

lemma Valid.eligible (v : t.Valid) (m : n ∈ t.all) : PackingGrid.Eligible t.plane n := by
  have h : Stab t.Z.ax (t.rect n).X ∧ Stab t.Z.ay (t.rect n).Y := by
    rcases mem_all.mp m with ⟨i,r,rfl⟩|⟨P,r,rfl⟩
    · rw [label_rect r.1]
      exact v.z.heavy v.h v.b v.pos r
    · rw [place_rect r.2.1]
      exact r.2.2.2
  rintro (_|_)
  · obtain ⟨x,mx,lo,hi⟩ := h.1
    exact ⟨x,mx,lo.le,hi.le⟩
  · obtain ⟨y,my,lo,hi⟩ := h.2
    exact ⟨y,my,lo.le,hi.le⟩

lemma Valid.count (v : t.Valid) (s : I ⊆ t.all) (p : PackingGrid.Packed t.plane I) :
    I.card ≤ t.G :=
  PackingGrid.packing_size I t.A.scale.g v.grid (fun _ m => v.eligible (s m)) p

lemma Valid.price (v : t.Valid) (m : n ∈ t.all) : 0 ≤ t.value n ∧
    t.value n ≤ t.A.scale.Γ^(t.A.scale.T+1) * t.B.lower t.j := by
  have l := v.payload_ok m
  refine ⟨v.h.profit l.sub,?_⟩
  calc
    t.A.W (t.payload n) ≤ t.A.cloud.mass (t.rect n) := l.toPacking.price v.h
    _ ≤ t.A.cloud.mass t.Q := v.h.mass_mono (fit m)
    _ ≤ t.A.scale.Γ * t.B.upper t.j := v.small
    _ ≤ t.A.scale.Γ * (t.A.scale.Γ^t.A.scale.T * t.B.lower t.j) :=
      mul_le_mul_of_nonneg_left (v.b.spread _) v.h.scales.gp.le
    _ = _ := by rw [pow_succ',mul_assoc]

lemma G_pos (t : Task) : 0 < (t.G : ℝ) := by
  unfold G
  positivity

lemma Valid.unit_pos (v : t.Valid) : 0 < t.unit :=
  div_pos (mul_pos v.h.scales.pos (v.b.positive _)) t.G_pos

lemma Valid.cap (v : t.Valid) (m : n ∈ t.all) : t.amount n ≤ t.J := by
  apply Nat.floor_le_of_le
  refine le_trans ?_ (Nat.le_ceil _)
  rw [div_le_iff₀ v.unit_pos]
  refine (v.price m).2.trans (le_of_eq ?_)
  have g := t.G_pos
  have a := v.h.scales.pos
  unfold unit
  field_simp

lemma Valid.layer (v : t.Valid) :
    Layer.Input t.plane t.all t.profit t.A.scale.g t.J := by
  refine ⟨v.grid,fun _ m => v.eligible m,?_⟩
  rintro n m (_|_) <;> rw [profit] <;> split
  all_goals first | exact Nat.zero_le _ | exact v.cap m

lemma protected_band {P : Box}
    (m : P ∈ (t.all ∩ t.prot).image t.rect) : P.Y ∈ t.Z.bands := by
  obtain ⟨n,h,rfl⟩ := mem_image.mp m
  obtain ⟨R,r,rfl⟩ := mem_prot.mp (mem_inter.mp h).2
  rw [place_rect r.2.1]
  exact r.2.2.1

lemma Valid.short (v : t.Valid) : Short.Valid t.problem t.plane t.all t.Z.rank := by
  refine ⟨fun _ m => fit m,fun i _ j _ => same t i j,?_,?_⟩
  · intro i _
    exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩
  · exact ⟨fun _ m => ⟨v.z.tree.rank_pos _ (protected_band m),v.z.height _ (protected_band m)⟩,
      fun _ m _ k => v.z.tree.laminar _ (protected_band m) _ (protected_band k),
      fun _ m _ k => v.z.nested _ (protected_band m) _ (protected_band k)⟩

end GridMW.Inner.Task
