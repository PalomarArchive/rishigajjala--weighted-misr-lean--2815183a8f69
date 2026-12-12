module

public import Inner.Solution

@[expose] public section

/-!
# Global finite lists

Every interval is specified by two coordinates. Split candidates require
at most four boxes. To make the latter enumeration independent of the
implementation of powersetCard, we prove equality to four rounds of
extending a list by at most one box per round.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

lemma interval_count (X : Finset ℝ) : (intervals X).card ≤ X.card^2 := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun I => (I.lo,I.hi)) ?_ ?_
  · exact fun _ m => mem_product.mpr (is_interval.mp m)
  · intro I _ J _ h
    exact Sweep.span_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma box_count (A : Board) :
    A.boxes.card ≤ A.gridX.card^2 * A.gridY.card^2 := by
  refine le_trans (card_biUnion_le_card_mul _ _ (intervals A.gridY).card
    (fun _ _ => card_image_le)) ?_
  exact Nat.mul_le_mul (interval_count _) (interval_count _)

lemma axes_count (A : Board) {m : ℕ} (x : A.gridX.card ≤ m) (y : A.gridY.card ≤ m) :
    A.boxes.card ≤ m^4 := by
  refine (box_count A).trans ?_
  rw [show m^4 = m^2 * m^2 from pow_add m 2 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left x 2) (Nat.pow_le_pow_left y 2)

def smallSets (X : Finset Box) : ℕ → Finset (Finset Box)
  | 0 => {∅}
  | k+1 =>
    let L := smallSets X k
    L ∪ X.biUnion (fun P => L.image (insert P))

lemma smallSets_count (X : Finset Box) (k : ℕ) :
    (smallSets X k).card ≤ (1 + X.card)^k := by
  induction k with
  | zero => simp [smallSets]
  | succ k ih =>
    rw [smallSets,pow_succ',add_mul,one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ih
      (card_biUnion_le_card_mul X _ _ (fun _ _ => card_image_le.trans ih)))

lemma mem_smallSets {X C : Finset Box} {k : ℕ} :
    C ∈ smallSets X k ↔ C ⊆ X ∧ C.card ≤ k := by
  induction k generalizing C with
  | zero =>
    rw [smallSets,mem_singleton]
    exact ⟨fun e => by subst C; simp,fun h => card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2)⟩
  | succ k ih =>
    rw [smallSets,mem_union,ih]
    constructor
    · rintro (⟨s,n⟩|m)
      · exact ⟨s,Nat.le_succ_of_le n⟩
      obtain ⟨P,p,e⟩ := mem_biUnion.mp m
      obtain ⟨T,t,rfl⟩ := mem_image.mp e
      obtain ⟨s,n⟩ := ih.mp t
      exact ⟨insert_subset p s,(card_insert_le _ _).trans (Nat.succ_le_succ n)⟩
    · rintro ⟨s,h⟩
      by_cases le : C.card ≤ k
      · exact .inl ⟨s,le⟩
      have pos : 0 < C.card := by omega
      obtain ⟨P,p⟩ := card_pos.mp pos
      exact .inr (mem_biUnion.mpr ⟨P,s p,mem_image.mpr ⟨C.erase P,
        ih.mpr ⟨(erase_subset _ _).trans s,by rw [card_erase_of_mem p]; omega⟩,
        insert_erase p⟩⟩)

theorem splits_enum (A : Board) (Q : Box) :
    A.splits Q = (smallSets A.boxes 4).filter (fun C => Pieces Q C ∧ Q ∉ C) := by
  ext C
  rw [split_iff,mem_filter,mem_smallSets]
  exact ⟨fun ⟨p,k,g,d⟩ => ⟨⟨fun _ m => is_box.mpr (g _ m),k⟩,p,d⟩,
    fun ⟨⟨s,k⟩,p,d⟩ => ⟨p,k,fun _ m => is_box.mp (s m),d⟩⟩

theorem split_count_sharp (A : Board) (Q : Box) :
    (A.splits Q).card ≤ (1+A.boxes.card)^4 := by
  rw [splits_enum]
  exact (card_filter_le _ _).trans (smallSets_count _ _)

theorem split_count (A : Board) (Q : Box) :
    (A.splits Q).card ≤ 5*(1+A.boxes.card)^4 := by
  have := split_count_sharp A Q
  omega

theorem candidate_count (t : Inner.Task) :
    t.all.card ≤ t.A.labels.card + t.A.boxes.card :=
  (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_filter_le _ _)) (card_image_le.trans (card_filter_le _ _)))

theorem name_count (t : Inner.Task) :
    t.names.length ≤ t.A.labels.card + t.A.boxes.card := by
  rw [Inner.Task.names,length_toList]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma proposal_count (A : Board) (B : Trial) (f : Menu) (j : ℕ)
    (old : Stage) (Q : Box) (ans : Stage) :
    (proposals A B f j old Q ans).card ≤
      (if Small A B j Q then (f A B j Q old).card else 0) + (1+A.boxes.card)^4 + 1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
    (Nat.add_le_add ?_ (card_image_le.trans (split_count_sharp A Q)))))
  split <;> simp

end GridMW
