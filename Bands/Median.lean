module

public import Bands.Choice
public import Bands.Peel

@[expose] public section

/-! The median step, with the middle and the two outer parts treated
separately. All witnesses for a costly middle part use the family before
the cheap vertical cuts. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

variable {B : Problem} {P Q : Box} {a b z : ℝ} {t n : ℕ}

abbrev LocalCut (B : Problem) (P : Box) (z a b : ℝ) :=
  Bracket B.ax P B.rect B.w (live B P) B.L z a b

def testAt (B : Problem) (P : Box) (a b : ℝ) : Test :=
  ⟨P,live B P,{a,b}⟩

lemma grid_strip (s : Site B P) (cut : LocalCut B P z a b)
    (m : Q ∈ strips P a b) : Site B Q := by
  refine ⟨btrans (cut.between.pieces.sub Q m) s.fit,
    (strips_same m).symm ▸ s.band,?_⟩
  have proper := Q.X.proper
  rcases mem_strips.mp m with (⟨l,r,e⟩|⟨l,r,e⟩)|⟨l,r,e⟩
  · constructor
    · rw [l,e]
      exact s.walls.left
    · rw [r]
      exact .inl (cut.left.resolve_left (by intro h; linarith))
  · constructor
    · rw [l]
      exact .inl (cut.right.resolve_left (by intro h; linarith))
    · rw [r,e]
      exact s.walls.right
  · constructor
    · rw [l,e]
      rcases cut.left with h|h
      · rw [h]
        exact s.walls.left
      · exact .inl h
    · rw [r,e]
      rcases cut.right with h|h
      · rw [h]
        exact s.walls.right
      · exact .inl h

lemma local_test (s : Site B P) (cut : LocalCut B P z a b) :
    Cheap B (testAt B P a b) := by
  refine ⟨s.fit,filter_subset _ _,fun _ m => (mem_live.mp m).2,?_,?_⟩
  · exact (card_insert_le a {b}).trans (by simp)
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact cut.lowL
    · obtain rfl := mem_singleton.mp h
      exact cut.lowR

lemma median_route (B : Problem) (P : Box) (a b : ℝ) (i : ℕ) (hi : i ∈ live B P) :
    (testAt B P a b).hits B i ∨ delegated B (strips P a b) i := by
  by_cases ha : (B.rect i).X.hit a
  · exact .inl ⟨hi,a,mem_insert_self _ _,ha⟩
  by_cases hb : (B.rect i).X.hit b
  · exact .inl ⟨hi,b,mem_insert_of_mem (mem_singleton_self _),hb⟩
  obtain ⟨li,fit⟩ := mem_live.mp hi
  obtain ⟨Q,hQ,h⟩ := strips_cover fit ha hb
  exact .inr ⟨Q,hQ,mem_live.mpr ⟨li,h⟩⟩

lemma end_overlap {I J : Span} {d : Bool} (h : J.hit (ep I d)) : Overlap I J := by
  cases d
  · exact overlap_of_bounds h.2 (h.1.trans I.proper)
  · exact overlap_of_bounds (I.proper.trans h.2) h.1

lemma core_corner (med : Median (ct B P) (cx B) z) (cut : LocalCut B P z a b)
    (m : Q ∈ sliver P.Y a b) : (ct B Q).Nonempty := by
  obtain ⟨u,ctu,e⟩ := med.chosen
  obtain ⟨l,r,y⟩ := mem_sliver.mp m
  obtain ⟨act,_,hy⟩ := mem_ct.mp ctu
  have g : a < b := by rw [← l,← r]; exact Q.X.proper
  have xh : Q.X.hit (cx B u) := by
    unfold Span.hit
    rw [l,r,e]
    exact cut.openMid g
  have yh : Q.Y.hit (cy B u) := y.symm ▸ hy
  have meet : (B.rect u.1).meets Q :=
    meet_of_overlap (end_overlap xh) (end_overlap yh)
  exact ⟨u,mem_ct.mpr ⟨⟨act.1,meet⟩,xh,yh⟩⟩

lemma core_evidence (cut : LocalCut B P z a b) (m : Q ∈ sliver P.Y a b) :
    Evidence B Q (live B P) := by
  obtain ⟨l,r,y⟩ := mem_sliver.mp m
  constructor
  · intro i h
    exact mem_union_right _ (mem_live.mp h).1
  · intro i h
    rw [y]
    exact overlap_of_within (mem_live.mp h).2.2
  · intro x hx e
    unfold Span.hit at e
    rw [l,r] at e
    exact lt_of_not_ge (cut.high x hx e.1 e.2)

lemma outer_half (med : Median (ct B P) (cx B) z) (cut : LocalCut B P z a b)
    (m : Q ∈ sides P a b) : 2 * (ct B Q).card ≤ (ct B P).card := by
  have sub : ct B Q ⊆ ct B P := ct_mono (cut.between.side_pieces.sub Q m)
  rcases mem_sides.mp m with ⟨_,r,_⟩|⟨l,_,_⟩
  · apply med.left_card sub
    intro u h
    exact ((mem_ct.mp h).2.1.2.trans_le r.le).trans_le cut.le
  · apply med.right_card sub
    intro u h
    exact (cut.ge.trans l.ge).trans_lt (mem_ct.mp h).2.1.1

lemma median_step (v : Valid B) (ih : Smaller B n) (le : fuel B (t+1) P ≤ n)
    (s : Site B P) (room : Room B P (t+1)) (ay : Stab B.ay P.Y)
    (clearX : ClearX B P) (clearY : ClearY B P) (ne : (ct B P).Nonempty) :
    Built B P (t+1) := by
  obtain ⟨z,med⟩ := median (ct B P) (cx B) ne
  obtain ⟨u,mu,e⟩ := med.chosen
  have hz : P.X.hit z := e ▸ (mem_ct.mp mu).2.1
  have pos (i) (hi : i ∈ live B P) : 0 ≤ B.w i :=
    (v.positive _ (mem_union_right _ (mem_live.mp hi).1)).le
  obtain ⟨a,b,cut⟩ := bracket B.ax P B.rect B.w (live B P) B.L z hz
    (fun _ h => (mem_live.mp h).2) pos
  have pcs := cut.between.pieces
  have same (Q) (hQ : Q ∈ strips P a b) := strips_same hQ
  have plans (Q) (hq : Q ∈ strips P a b) :
      Makes B Q t (B.rank P.Y) (charge B t Q) := by
    have sub := pcs.sub _ hq
    have sy := same Q hq
    have sm := grid_strip s cut hq
    have lt := (fuel_med B t sub sy).trans_le le
    suffices plan : Built B Q t from
      plan.weaken le_rfl (le_of_eq (congrArg B.rank sy)) le_rfl
    rcases mem_union.mp hq with out | mid
    · exact ih Q t lt sm (room.half ne sy (outer_half med cut out))
    · by_cases anch : Stab B.ax Q.X
      · have clear : ClearY B Q := by
          intro i hi
          rw [sy]
          exact clearY _ (active_mono sub hi)
        exact horizontal v ih lt.le sm (room.sub sub sy) (sy.symm ▸ ay) clear
          (yt_pos_of_corner (core_corner med cut mid)) (core_evidence cut mid)
      · exact omittedPlan (.inl anch) _ _ (charge_pos _ _ _)
  have joined := combine pcs (charge B t) plans
  have plan := joined.check (goal' := fun i => i ∈ live B P) _ (local_test s cut)
    (brefl P) (median_route B P a b)
  exact plan.weaken le_rfl le_rfl (charge_median v s pcs same
    (strips_card P a b) clearX ne t)

end Bands
