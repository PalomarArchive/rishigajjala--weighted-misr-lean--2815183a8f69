module

public import Double.Geometry

@[expose] public section

/-! Greedy construction of all the windows and their weight bound. -/
noncomputable section
open Classical Finset
namespace CutCount

variable {S : Scene} {I : Span} {L : ℝ} {p : HSupport}

lemma runs_exist (pk : Packing S) (T : Tested L S p)
    (E : Finset ℝ) (anchors : ∀ y, y ∈ E ↔ y ∈ p.anchor ∧ I.hit y) :
    ∃ C, Certificate S p I C := by
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · let z := E.min' ne
      have ez : z ∈ E := min'_mem _ _
      obtain ⟨az,iz⟩ := (anchors _).mp ez
      let jobs := (p.members).filter fun i => (S.rect i).X.hit z
      have nonempty : jobs.Nonempty := by
        by_contra lack
        have emp : jobs = ∅ := not_nonempty_iff_eq_empty.mp lack
        have load := T.anchor_load z az
        unfold HSupport.load at load
        rw [show (p.members).filter (fun i => (S.rect i).X.hit z) = ∅ from emp,
          sum_empty,mul_zero] at load
        exact not_lt.mpr (sum_nonneg (fun i hi => pk.nonneg i (T.list_sub hi))) load
      obtain ⟨k,mk,far⟩ := exists_max_image jobs (fun i => (S.rect i).X.hi) nonempty
      obtain ⟨ak,hz⟩ := mem_filter.mp mk
      let F := E.filter fun y => (S.rect k).X.hit y
      have fz : z ∈ F := mem_filter.mpr ⟨ez,hz⟩
      let w := F.max' ⟨z,fz⟩
      have fw : w ∈ F := max'_mem _ _
      have zw : z ≤ w := le_max' _ _ fz
      obtain ⟨ew,hw⟩ := mem_filter.mp fw
      have wi := ((anchors w).mp ew).2.2
      let J : Span := ⟨w,I.hi,wi⟩
      let E' := E.filter fun x => w < x
      have small : E' ⊂ E :=
        ⟨filter_subset _ _,fun sub => (lt_irrefl w) (mem_filter.mp (sub ew)).2⟩
      have start (y) (ay : y ∈ p.anchor) (iy : I.hit y) : z ≤ y :=
        min'_le _ _ ((anchors _).mpr ⟨ay,iy⟩)
      have recAnchors (y) : y ∈ E' ↔ y ∈ p.anchor ∧ J.hit y := by
        rw [show E' = E.filter (fun x => w < x) from rfl, mem_filter, anchors]
        exact ⟨fun m => ⟨m.1.1,m.2,m.1.2.2⟩,
          fun m => ⟨⟨m.1,(iz.1.trans_le zw).trans m.2.1,m.2.2⟩,m.2.1⟩⟩
      obtain ⟨W,rest⟩ := ih E' small recAnchors
      apply extend_runs az iz zw wi start ak hz hw _ rest
      intro i mi zi y ay iy yi
      have seen : (S.rect k).X.hit y :=
        ⟨hz.1.trans_le (start y ay iy),yi.2.trans_le (far i (mem_filter.mpr ⟨mi,zi⟩))⟩
      exact le_max' _ _ (show y ∈ F from mem_filter.mpr ⟨(anchors _).mpr ⟨ay,iy⟩,seen⟩)
    · exact empty_runs (fun z az iz => ne ⟨z,(anchors z).mpr ⟨az,iz⟩⟩)

def plan (S : Scene) (p : HSupport) : Runs :=
  if e : ∃ C, Certificate S p p.box.X C then e.choose else ⟨∅,∅,∅⟩

lemma certified (pk : Packing S) (T : Tested L S p) :
    Certificate S p p.box.X (plan S p) := by
  have e := runs_exist (I := p.box.X) pk T ((p.anchor).filter p.box.X.hit)
    (fun _ => mem_filter)
  unfold plan
  rw [dite_eq_left e]
  exact e.choose_spec

lemma pivot_count (h : 1 ≤ L) (pk : Packing S) (T : Tested L S p) :
    (((plan S p).pivots).card : ℝ) ≤ L := by
  let C := plan S p
  have ok := certified pk T
  have upper : (∑ z ∈ C.pivots, p.load S.rect S.w z) ≤ ∑ i ∈ p.members, S.w i := by
    unfold HSupport.load
    rw [turn_sum C.pivots (p.members) (fun z i => (S.rect i).X.hit z) (fun _ i => S.w i)]
    apply sum_le_sum
    intro i hi
    have cnt : (C.pivots.filter fun z => (S.rect i).X.hit z).card ≤ 1 := by
      rw [card_le_one]
      exact fun z hz w hw => ok.single i hi z (mem_filter.mp hz).1 w (mem_filter.mp hw).1
        (mem_filter.mp hz).2 (mem_filter.mp hw).2
    have bound := sum_by_card (w := fun _ => S.w i) (fun _ _ => le_rfl)
      (pk.nonneg _ (T.list_sub hi))
      (show ((C.pivots.filter fun z => (S.rect i).X.hit z).card : ℝ) ≤ 1 by exact_mod_cast cnt)
    simpa only [one_mul] using bound
  by_cases ne : C.pivots.Nonempty
  · have strict := sum_lt_sum_of_nonempty ne (fun z hz => T.anchor_load z (ok.starts z hz).1)
    rw [sum_const,nsmul_eq_mul,← mul_sum] at strict
    have more := strict.trans_le (mul_le_mul_of_nonneg_left upper (by linarith))
    have u := sum_nonneg (s := p.members) (f := S.w) (fun i hi => pk.nonneg i (T.list_sub hi))
    by_contra! large
    exact not_lt.mpr (mul_le_mul_of_nonneg_right large.le u) more
  · change (C.pivots.card : ℝ) ≤ L
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    linarith

abbrev marks (S : Scene) (p : HSupport) := (plan S p).gaps
abbrev picks (S : Scene) (p : HSupport) := (plan S p).witnesses

def flagged (S : Scene) (p : HSupport) (z : ℝ) : Prop :=
  ∃ g ∈ marks S p, g.closed z

def ends (S : Scene) (p : HSupport) : Finset ℝ :=
  (marks S p).image Span.lo ∪ (marks S p).image Span.hi

lemma pick_count (h : 1 ≤ L) (pk : Packing S) (T : Tested L S p) :
    ((picks S p).card : ℝ) ≤ L :=
  le_trans (by exact_mod_cast (certified pk T).count) (pivot_count h pk T)

lemma mark_count (h : 1 ≤ L) (pk : Packing S) (T : Tested L S p) :
    ((marks S p).card : ℝ) ≤ 2 * L := by
  have le : ((marks S p).card : ℝ) ≤ (plan S p).pivots.card + (1 : ℝ) := by
    exact_mod_cast (certified pk T).gaps_count
  linarith [pivot_count h pk T]

lemma few_ends (h : 1 ≤ L) (pk : Packing S) (t : Tested L S p) :
    ((ends S p).card : ℝ) ≤ 4 * L := by
  have m := mark_count h pk t
  have f (v : Span → ℝ) : (((marks S p).image v).card : ℝ) ≤ 2 * L :=
    le_trans (by exact_mod_cast card_image_le) m
  unfold ends
  apply (set_union_card _ _).trans
  linarith [f Span.lo, f Span.hi]

end CutCount
