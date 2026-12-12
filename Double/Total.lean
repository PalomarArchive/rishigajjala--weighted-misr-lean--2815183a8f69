module

public import Double.Fees

@[expose] public section

/-! Summing the two charges and choosing one mark in each direction. -/
noncomputable section
open Classical Finset
namespace CutCount

variable {S : Scene} {A B : Side} {p : HSupport} {L : ℝ}

def paysHere (S : Scene) (A B : Side) (i : ℕ) :=
  atGap S A i ∨ atBoundary S A B i

lemma one_box (h : 2 ≤ L) (pk : Packing S) (a : Ready L S A)
    (b : Ready L S.turn B) (hp : p ∈ A.boxes) :
    Pays (owned S A p) S.w (paysHere S A B) (8 * L^4 * p.cap) := by
  intro I sub good
  have H : 1 ≤ L := by linarith
  have bound := (gap_fee H pk a hp).either (boundary_fee H pk a b hp)
  refine (bound I sub good).trans ?_
  have hn := (a.tested p hp).nonneg
  have hL : 0 < L := by linarith
  have he : 0 ≤ (L-2) * (4 * L^3 + 8 * L^2 + 12 * L) * p.cap :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by positivity)) hn
  linarith only [he, show 0 ≤ L * p.cap by positivity]

lemma per_direction (h : 2 ≤ L) (pk : Packing S) (a : Ready L S A)
    (b : Ready L S.turn B) :
    Pays S.events S.w (paysHere S A B) (8 * L^4 * ∑ p ∈ A.boxes, p.cap) := by
  intro I sub good
  rw [mul_sum]
  apply group_sum (fun i p => A.owner i = p) (fun i hi => pk.positive (sub hi))
    (fun i hi => ⟨_,a.valid i (sub hi),rfl⟩)
  intro p hp
  let J := portion I fun i => A.owner i = p
  have sj : J ⊆ I := portion_sub _ _
  have incl : J ⊆ owned S A p := by
    intro i hi
    have own : A.owner i = p := portion_get (P := fun j => A.owner j = p) hi
    exact mem_filter.mpr ⟨sub (sj hi),own⟩
  exact one_box h pk a b hp J incl (fun i hi => good i (sj hi))

lemma covered (pk : Packing S) (aplan : Ready L S A) (bplan : Ready L S.turn B)
    (i : ℕ) (hi : i ∈ S.events) :
    paysHere S A B i ∨ paysHere S.turn B A i := by
  by_cases a : paysHere S A B i
  · exact .inl a
  by_cases b : paysHere S.turn B A i
  · exact .inr b
  exact (no_cross pk aplan bplan hi (fun h => a (.inl h)) (fun h => b (.inl h))
    (fun h => a (.inr h)) (fun h => b (.inr h))).elim

lemma designate {E : Finset ℕ} {rect : ℕ → Box} {w : ℕ → ℝ} {H : Finset HSupport}
    (marked : ∀ i ∈ E, Mark H (rect i) (w i)) :
    ∃ (A : Side) (y : ℕ → ℝ), A.boxes = H ∧ ∀ i ∈ E,
      A.owner i ∈ H ∧ (rect i).within (A.owner i).box ∧
      y i ∈ (A.owner i).lines ∧ (rect i).Y.hit (y i) ∧ w i ≤ (A.owner i).cap := by
  have each (i : ℕ) : ∃ a : HSupport × ℝ, i ∈ E →
      a.1 ∈ H ∧ (rect i).within a.1.box ∧
        a.2 ∈ a.1.lines ∧ (rect i).Y.hit a.2 ∧ w i ≤ a.1.cap := by
    by_cases hi : i ∈ E
    · obtain ⟨p,hp,⟨hp',y,hy,hiy⟩,hw⟩ := marked _ hi
      exact ⟨(p,y), fun _ => ⟨hp,hp',hy,hiy,hw⟩⟩
    · exact ⟨(⟨rect i,∅,∅,∅,0⟩,0),fun h => (hi h).elim⟩
  exact ⟨⟨H, fun i => (each i).choose.1⟩, fun i => (each i).choose.2, rfl,
    fun i => (each i).choose_spec⟩

theorem solveDoubleCutBound : DoubleCutBound := by
  intro L F E rect w H V h hn hp he ah bv marked
  obtain ⟨A,y,rfl,ha⟩ := designate (w := w) (rect := rect) (fun i hi => (marked i hi).1)
  obtain ⟨B,x,rfl,hb⟩ := designate (w := w) (rect := fun i => (rect i).turn)
    (fun i hi => (marked i hi).2)
  let S : Scene := ⟨F,rect,w,E,x,y⟩
  have pk : Packing S := ⟨hn,fun i hi j hj u v hu hv => hp i hi j hj ⟨u,v,hu,hv⟩,
    he,fun i hi => ⟨(hb i hi).2.2.2.1, (ha i hi).2.2.2.1⟩⟩
  have a : Ready L S A := ⟨ah,fun i hi => (ha i hi).1,fun i hi => (ha i hi).2.2.1,
    fun i hi => (ha i hi).2.1,fun i hi => (ha i hi).2.2.2.2⟩
  have b : Ready L S.turn B := ⟨bv,fun i hi => (hb i hi).1,fun i hi => (hb i hi).2.2.1,
    fun i hi => (hb i hi).2.1,fun i hi => (hb i hi).2.2.2.2⟩
  have first := per_direction h pk a b
  have second := per_direction h pk.turn b a
  rw [mul_add]
  exact first.either second S.events (Subset.refl _) (covered pk a b)

end CutCount
