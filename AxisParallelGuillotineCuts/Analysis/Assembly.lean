module

public import AxisParallelGuillotineCuts.Analysis.Geometry.Staircase
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine.Staircase
open AxisParallelGuillotineCuts.Guillotine Finset
noncomputable section
open Classical

abbrev Site (N : ℕ) := Bool × Fin N
abbrev BlueIndex (N k : ℕ) := Fin N × Fin k

def blueAt {N k : ℕ} (v : BlueIndex N k) : Box := blue N k v.1 v.2
def blues (N k : ℕ) : Finset Box := univ.image (@blueAt N k)
def packets {N : ℕ} (copies : Site N → Finset Box) : Finset Box := univ.biUnion copies
def assembled {N : ℕ} (k : ℕ) (copies : Site N → Finset Box) := packets copies ∪ blues N k

def Within (r H : Box) : Prop :=
  H.left < r.left ∧ r.right < H.right ∧ H.bot < r.bot ∧ r.top < H.top

theorem boxes_irrefl (r : Box) : ¬DisjointBoxes r r := by
  intro h
  rcases h with h|h|h|h <;> linarith [r.width_pos,r.height_pos]

theorem boxes_symm {r q : Box} (h : DisjointBoxes r q) : DisjointBoxes q r := by
  unfold DisjointBoxes at *; tauto

theorem disjoint_within_left {r H q : Box} (rH : Within r H) (h : DisjointBoxes H q) :
    DisjointBoxes r q := by
  obtain ⟨a,b,c,d⟩ := rH
  rcases h with h|h|h|h
  · exact Or.inl (b.trans h)
  · exact Or.inr (Or.inl (h.trans a))
  · exact Or.inr (Or.inr (Or.inl (d.trans h)))
  · exact Or.inr (Or.inr (Or.inr (h.trans c)))

theorem blueAt_injective (N k : ℕ) : Function.Injective (@blueAt N k) := by
  intro a b eq
  by_contra neq
  have hd : DisjointBoxes (blueAt a) (blueAt b) := blue_disjoint (by simpa only [Prod.mk.eta] using neq)
  rw [eq] at hd
  exact boxes_irrefl _ hd

theorem card_blues (N k : ℕ) : (blues N k).card = N*k := by
  simp [blues,Finset.card_image_of_injective _ (blueAt_injective N k)]

theorem pack_blues (N k : ℕ) : Packing (blues N k) := by
  intro r hr q hq neq
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  apply blue_disjoint
  intro eq
  exact neq (congrArg blueAt eq)

theorem inside_distinct {N : ℕ} {i j : Site N} {a b : Box}
    (neq : i ≠ j) (ha : Within a (host i.1 i.2)) (hb : Within b (host j.1 j.2)) :
    DisjointBoxes a b := by
  obtain ⟨_,_,ca,da⟩ := ha
  obtain ⟨_,_,cb,db⟩ := hb
  rcases host_heights (show (i.1,i.2) ≠ (j.1,j.2) by simpa using neq) with h|h
  · exact Or.inr (Or.inr (Or.inl (da.trans (h.trans cb))))
  · exact Or.inr (Or.inr (Or.inr (db.trans (h.trans ca))))

theorem packing_assembled {N k n : ℕ} (copies : Site N → Finset Box)
    (inside : ∀ i, ∀ r ∈ copies i, Within r (host i.1 i.2))
    (pack : ∀ i, Packing (copies i)) (size : ∀ i, (copies i).card = n) :
    Packing (assembled k copies) ∧ (assembled k copies).card = N*(2*n+k) := by
  have diff {i j : Site N} (h : i ≠ j) : Disjoint (copies i) (copies j) := by
    apply Finset.disjoint_left.mpr
    intro q qi qj
    exact boxes_irrefl _ (inside_distinct h (inside _ _ qi) (inside _ _ qj))
  have pb {q r} (qp : q ∈ packets copies) (rb : r ∈ blues N k) : DisjointBoxes q r := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp qp
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp rb
    exact disjoint_within_left (inside _ _ hi) (host_blue i.1 i.2 v.1 v.2)
  constructor
  · intro q hq r hr neq
    rcases Finset.mem_union.mp hq with qp|qb <;> rcases Finset.mem_union.mp hr with rp|rb
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp qp
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp rp
      by_cases h : i = j
      · subst j; exact pack i q hi r hj neq
      · exact inside_distinct h (inside _ _ hi) (inside _ _ hj)
    · exact pb qp rb
    · exact boxes_symm (pb rp qb)
    · exact pack_blues _ _ q qb r rb neq
  · have dis : Disjoint (packets copies) (blues N k) :=
      Finset.disjoint_left.mpr (fun q hq hb => boxes_irrefl q (pb hq hb))
    have pd : ((univ : Finset (Site N)) : Set (Site N)).PairwiseDisjoint copies :=
      fun _ _ _ _ ne => diff ne
    rw [assembled,Finset.card_union_of_disjoint dis,card_blues,packets,Finset.card_biUnion pd]
    simp [size,Site]
    ring

end
end AxisParallelGuillotineCuts.Guillotine.Staircase
