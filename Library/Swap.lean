module

public import Library.Rank

@[expose] public section

/-! A simultaneous replacement at all bags, including their fillings. -/
open Classical Finset
noncomputable section
namespace PackingGrid
namespace Table

variable {b g h : ℕ} {A : Table b} {r s u v x y a : ℕ} {S : IDs} {d : Direction}

lemma symm_meet {D : Plane} (m : Meets D x y) : Meets D y x := by
  intro k
  obtain ⟨z,hx,hy⟩ := m k
  exact ⟨z,hy,hx⟩

lemma self_meet (D : Plane) (i : ℕ) : Meets D i i :=
  fun _ => overlap_1d (D.rect i _).positive (D.rect i _).positive

lemma move_contact {D : Plane} (e : SameBlock D x y) (m : Contact D a y) :
    Contact D x a := by
  intro k
  rw [(e k).1, (e k).2]
  exact (m k).symm

lemma side_inequality {D : Plane} (ea : Eligible D a) (ex : Eligible D x)
    (side : SideToward D a x d) (clean : ¬ Meets D a x) :
    lastEnd D a d ≤ firstEnd D x d := by
  unfold SideToward at side
  unfold lastEnd firstEnd
  split_ifs at side ⊢
  · exact neg_le_neg ((side_test ex ea side).mp (fun m => clean (symm_meet m)))
  · exact (side_test ea ex side).mp clean

lemma clear_of_order {D : Plane} (ord : lastEnd D a d ≤ firstEnd D x d) :
    ¬ Meets D x a := by
  intro m
  obtain ⟨z,hx,ha⟩ := m d.1
  unfold lastEnd firstEnd at ord
  split_ifs at ord
  · exact not_lt_of_ge (neg_le_neg_iff.mp ord) (ha.1.trans hx.2)
  · exact not_lt_of_ge ord (hx.1.trans ha.2)

/-- Test a retained record at the original incoming endpoint. -/
lemma fits (ok : A.Valid g) (pr : r ∈ A.pool) (rep : A.Represents S r u)
    (gate : A.incoming r = some (a,d)) (mx : x ∈ A.labels u) (hit : Contact A.plane a x) :
    lastEnd A.plane a d ≤ firstEnd A.plane x d := by
  obtain ⟨a',gate',same⟩ := ok.ports _ pr _ rep.1 _ _ gate
  obtain ⟨ea, good⟩ := ok.incomingTest _ rep.1.1 _ _ gate'
  obtain ⟨clean,side⟩ := good _ mx
  have hit' : Contact A.plane a' x := by
    intro i
    rw [← (same i).1, ← (same i).2]
    exact hit i
  have lim := rep.2.1
  simp only [limit, gate, gate'] at lim
  exact lim.trans (side_inequality ea (ok.eligible _ rep.1.1 _ mx) (side hit') clean)

variable {R : ℕ → IDs} {B : IDs} {tier : ℕ → ℕ} {w : ℕ → ℕ}

def Choices (A : Table b) (R : ℕ → IDs) (B : IDs) (tier w : ℕ → ℕ) : Prop :=
  ∀ i ∈ B, A.Represents (R (tier i)) i (w i) ∧ A.labels (w i) ⊆ R (tier i + 1)

lemma choose_reps (run : A.Run g h R) (shape : A.Layout h B tier) :
    ∃ w, A.Choices R B tier w := by
  have ex (i : ℕ) : ∃ u, i ∈ B → A.Represents (R (tier i)) i u ∧
      A.labels u ⊆ R (tier i + 1) := by
    by_cases hi : i ∈ B
    · obtain ⟨u,m⟩ := (run.2 _ (shape.depth _ hi)).covers i (shape.pool hi)
      exact ⟨u,fun _ => m⟩
    · exact ⟨0,fun m => (hi m).elim⟩
  exact ⟨fun i => (ex i).choose, fun i => (ex i).choose_spec⟩

lemma separate_ordered (ok : A.Valid g) (run : A.Run g h R) (shape : A.Layout h B tier)
    (rep : A.Choices R B tier w) (hr : r ∈ B) (hs : s ∈ B) (ne : r ≠ s) (ord : tier r ≤ tier s)
    (mx : x ∈ A.labels (w r)) (my : y ∈ A.labels (w s)) : ¬ Meets A.plane x y := by
  intro m
  have ru := (rep _ hr).1
  have sv := (rep _ hs).1
  have hit := contact_of_meets m
  obtain ⟨dep,k,e,eq,gate⟩ := shape.contacts _ hr _ hs ne ord
    _ ru.1 _ sv.1 _ mx _ my hit
  subst y
  have same := ok.slots _ (shape.pool hs) _ sv.1 k
  have test := fits ok (shape.pool hr) ru gate mx (move_contact same hit)
  have listed : x ∈ R (tier s) :=
    run_mono run dep (shape.depth _ hs).le ((rep _ hr).2 mx)
  exact clear_of_order ((rank_test listed sv k e).mp test) m

lemma separate (ok : A.Valid g) (run : A.Run g h R) (shape : A.Layout h B tier)
    (rep : A.Choices R B tier w) (hr : r ∈ B) (hs : s ∈ B) (ne : r ≠ s)
    (mx : x ∈ A.labels (w r)) (my : y ∈ A.labels (w s)) : ¬ Meets A.plane x y := by
  rcases le_total (tier r) (tier s) with lt|lt
  · exact separate_ordered ok run shape rep hr hs ne lt mx my
  · exact fun m => separate_ordered ok run shape rep hs hr ne.symm lt my mx (symm_meet m)

lemma simultaneous (ok : A.Valid g) (run : A.Run g h R) (shape : A.Layout h B tier) :
    A.Covers (R h) B := by
  obtain ⟨w,rep⟩ := choose_reps run shape
  let f := fun r => A.labels (w r)
  have dis : (↑B : Set ℕ).PairwiseDisjoint f := by
    intro r hr s hs ne
    exact disjoint_left.mpr (fun x mx my =>
      separate ok run shape rep hr hs ne mx my (self_meet _ x))
  refine ⟨B.biUnion f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r,hr,mx⟩ := mem_biUnion.mp hx
    exact run_mono run (shape.depth r hr) le_rfl ((rep r hr).2 mx)
  · intro x hx y hy ne
    obtain ⟨r,hr,mx⟩ := mem_biUnion.mp hx
    obtain ⟨s,hs,my⟩ := mem_biUnion.mp hy
    by_cases eq : r = s
    · subst s
      exact ok.packing _ (rep r hr).1.1.1 _ mx _ my ne
    · exact separate ok run shape rep hr hs eq mx my
  intro q
  rw [sum_biUnion dis]
  exact sum_congr rfl (fun r hr => ok.totals _ (shape.pool hr) _ (rep r hr).1.1 q)

end Table

theorem representatives : RepresentativeTheorem := by
  intro b A g h ok
  refine ⟨Table.build ok h, ?_⟩
  intro R run
  obtain ⟨size,legal⟩ := Table.run_bound run h le_rfl
  exact ⟨size,legal,fun _ _ shape => Table.simultaneous ok run shape⟩

end PackingGrid
