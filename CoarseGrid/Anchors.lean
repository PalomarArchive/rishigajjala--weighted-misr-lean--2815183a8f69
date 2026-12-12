module

public import CoarseGrid.Greedy

@[expose] public section

/-! The two local grids and their mass bounds. -/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild

variable {A : Board} {B : Trial} {j : ℕ} {Q : Box} {G : Finset ℝ}
  {I : Span} {f : Atom → ℝ}

def anchors (A : Board) (B : Trial) (j : ℕ) (Q : Box) (I : Span) (f : Atom → ℝ) :=
  insert I.lo (insert I.hi (pick f A.cloud.price (B.cap A.scale j) (A.cloud.inside Q)))

abbrev xgrid (A : Board) (B : Trial) (j : ℕ) (Q : Box) :=
  anchors A B j Q Q.X A.cloud.x

abbrev ygrid (A : Board) (B : Trial) (j : ℕ) (Q : Box) :=
  anchors A B j Q Q.Y A.cloud.y

lemma walls (A : Board) (B : Trial) (j : ℕ) (Q : Box) (I : Span) (f : Atom → ℝ) :
    Ends (anchors A B j Q I f) I :=
  ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩

lemma on_axis (h : A.Valid) (b : B.Valid A) (e : Ends G I)
    (coord : ∀ u ∈ A.cloud.atoms, f u ∈ G) :
    anchors A B j Q I f ⊆ G := by
  intro z hz
  rcases mem_insert.mp hz with rfl|m
  · exact e.1
  rcases mem_insert.mp m with rfl|m
  · exact e.2
  have hw (u) (hu : u ∈ A.cloud.inside Q) := h.mass u (mem_filter.mp hu).1
  have sub := (pick_accurate (x := f) (b.cap_pos h j) hw).sub
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (sub m)
  exact coord u (mem_filter.mp hu).1

lemma digit (a : Scale) :
    (((a.D^32)^(a.T+2) : ℕ) : ℝ) = a.Γ^(a.T+2) := by
  unfold Scale.Γ Scale.L
  push_cast
  rw [← pow_mul (a.D : ℝ) 4 8]

lemma budget (h : A.Valid) (b : B.Valid A) (sm : Small A B j Q) :
    A.cloud.mass Q ≤ A.scale.Γ^(A.scale.T+2) * B.cap A.scale j := by
  have hp := h.scales.gp
  calc
    _ ≤ A.scale.Γ * B.upper j := sm
    _ ≤ A.scale.Γ * (A.scale.Γ^A.scale.T * B.lower j) :=
      mul_le_mul_of_nonneg_left (b.spread j) hp.le
    _ = _ := by
      unfold Trial.cap
      rw [pow_succ,pow_succ]
      field_simp

lemma size (h : A.Valid) (b : B.Valid A) (sm : Small A B j Q)
    (I : Span) (f : Atom → ℝ) : (anchors A B j Q I f).card ≤ A.scale.g := by
  let W := pick f A.cloud.price (B.cap A.scale j) (A.cloud.inside Q)
  have hw (u) (hu : u ∈ A.cloud.inside Q) := h.mass u (mem_filter.mp hu).1
  have bill : (W.card : ℝ) * B.cap A.scale j ≤ A.cloud.mass Q :=
    (pick_accurate (b.cap_pos h j) hw).count
  have cnt : (W.card : ℝ) ≤ A.scale.Γ^(A.scale.T+2) :=
    le_of_mul_le_mul_right (bill.trans (budget h b sm)) (b.cap_pos h j)
  rw [← digit] at cnt
  have lim : W.card ≤ (A.scale.D^32)^(A.scale.T+2) := by exact_mod_cast cnt
  have i := card_insert_le I.hi W
  have z := card_insert_le I.lo (insert I.hi W)
  change (insert I.lo (insert I.hi W)).card ≤ 2 + (A.scale.D^32)^(A.scale.T+2)
  omega

lemma gap_axis (h : A.Valid) (b : B.Valid A) {J : Span}
    (gap : ¬ Stab (anchors A B j Q I f) J) :
    (∑ u ∈ A.cloud.inside Q with J.hit (f u), A.cloud.price u) ≤ B.cap A.scale j := by
  have hw (u) (hu : u ∈ A.cloud.inside Q) := h.mass u (mem_filter.mp hu).1
  apply le_of_lt
  apply (pick_accurate (x := f) (b.cap_pos h j) hw).gap
  exact fun ⟨_,m,e⟩ => gap ⟨_,mem_insert_of_mem (mem_insert_of_mem m),e⟩

lemma gapX (h : A.Valid) (b : B.Valid A) (fit : I.within Q.X)
    (gap : ¬ Stab (xgrid A B j Q) I) :
    A.cloud.mass ⟨I,Q.Y⟩ ≤ B.cap A.scale j := by
  have eq : A.cloud.inside ⟨I,Q.Y⟩ =
      (A.cloud.inside Q).filter (fun u => I.hit (A.cloud.x u)) := by
    ext u
    simp only [Cloud.inside,mem_filter]
    exact ⟨fun ⟨m,x,y⟩ => ⟨⟨m,shup fit x,y⟩,x⟩,
      fun ⟨⟨m,_,y⟩,x⟩ => ⟨m,x,y⟩⟩
  rw [Cloud.mass,eq]
  exact gap_axis h b gap

lemma gapY (h : A.Valid) (b : B.Valid A) (fit : I.within Q.Y)
    (gap : ¬ Stab (ygrid A B j Q) I) :
    A.cloud.mass ⟨Q.X,I⟩ ≤ B.cap A.scale j := by
  have eq : A.cloud.inside ⟨Q.X,I⟩ =
      (A.cloud.inside Q).filter (fun u => I.hit (A.cloud.y u)) := by
    ext u
    simp only [Cloud.inside,mem_filter]
    exact ⟨fun ⟨m,x,y⟩ => ⟨⟨m,x,shup fit y⟩,y⟩,
      fun ⟨⟨m,x,_⟩,y⟩ => ⟨m,x,y⟩⟩
  rw [Cloud.mass,eq]
  exact gap_axis h b gap

lemma capacity (h : A.Valid) : A.scale.g < A.scale.D^(A.scale.k-1) := by
  let D := A.scale.D
  let T := A.scale.T
  have hd : 4 ≤ D := (by decide : 4 ≤ 262144).trans h.scales.large
  have hd' : 1 ≤ D := by omega
  have v : 4 ≤ D^32 := hd.trans (le_self_pow₀ hd' (by decide))
  have v' : 1 ≤ D^32 := by omega
  have p : 1 ≤ (D^32)^(T+2) := one_le_pow₀ v'
  have q := Nat.mul_le_mul_left ((D^32)^(T+2)) v
  change 2+(D^32)^(T+2) < D^(32*(T+3))
  rw [pow_mul D 32 (T+3),pow_succ (D^32) (T+2)]
  omega

end GridMW.CoarseBuild
