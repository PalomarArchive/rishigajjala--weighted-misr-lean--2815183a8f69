module

public import WeightBits.Direct
public import WeightBits.Visits

@[expose] public section

/-!
# Bit bound for the count-based algorithm on the original input

Discarding zero weights only shortens the supplied encoding. If a positive
label remains, the bound applies to the actual filtered instance and to
every deletion trial in either orientation. In the empty case the algorithm
returns immediately and has no visit or table stages.
-/
open Classical Finset MWISR.LPShare GridMW.Points
noncomputable section
namespace GridMW.WeightBits

variable {A : Board} {s I : IDSet} {w : MWISR.Values}

def Counts.turn (c : Counts A) : Counts A.turn := ⟨c.count,c.total,c.price⟩

def restrict (E : Encoding s w) (h : I ⊆ s) : Encoding I w :=
  ⟨E.num,E.den,E.numBits,E.denBits,fun _ m => E.positive _ (h m),
    fun _ m => E.value _ (h m),fun _ m => E.num_lt _ (h m),fun _ m => E.den_lt _ (h m)⟩

lemma restrict_bits (E : Encoding s w) (h : I ⊆ s) : (restrict E h).bits ≤ E.bits :=
  sum_le_sum_of_subset h

structure AllNumbers (ε : ℝ) (X : Instance) (E : Encoding X.s X.w) (d : ℕ) : Prop where
  visit : Initial X E d
  table : Covered (visitBoard X ε) d
  horizontal : Direct (visitBoard X ε) E X.run.count (toleranceDen ε) d
  vertical : Direct (visitBoard X ε).turn E X.run.count (toleranceDen ε) d

lemma all_numbers (ε : ℝ) (he : 0 < ε) (X : Instance) (E : Encoding X.s X.w)
    (a : Ready X) :
    AllNumbers ε X E (10*chunk (visitBoard X ε).scale (toleranceDen ε) X.n E.bits 0) := by
  let A := visitBoard X ε
  have h : A.Valid := visit_valid a he
  have ne : A.labels.Nonempty := a.ne
  have p := toleranceDen_pos ε
  have acc : A.scale.α = 1/(toleranceDen ε:ℝ) := tolerance_eq _
  let c : Counts A := gridCounts a ε
  have b : source X.n E.bits 0 + 1 ≤ 10 * chunk A.scale (toleranceDen ε) X.n E.bits 0 := by
    unfold chunk
    omega
  have u := direct (A := A) E h ne p acc c
  have v := direct (A := A.turn) E h.transpose ne p acc c.turn
  have t := (encoded_counts (A := A) E h ne p acc c).covered h
  exact ⟨initial_data E a b,t,u,v⟩

/-- The exponent is uniform in the original family and its binary
encoding. The numerical certificate includes all integer cross products
of the global tests and the operands of every candidate quotient. -/
theorem integer_grid (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) (E : Encoding s w),
      (positive s w).Nonempty → ∃ d : ℕ, d+1 ≤ (s.card+E.bits+2)^k ∧
        AllNumbers ε ⟨positive s w,R,w⟩ (restrict E (filter_subset _ _)) d := by
  obtain ⟨k,hk⟩ := polynomial (toleranceDen ε)
  refine ⟨k,?_⟩
  intro s R w E ne
  let X : Instance := ⟨positive s w,R,w⟩
  have sub : X.s ⊆ s := filter_subset _ _
  let F := restrict E sub
  have a : Ready X := ⟨ne,fun _ m => (mem_filter.mp m).2⟩
  refine ⟨_,?_,all_numbers ε he X F a⟩
  change width (parameters (tolerance ε) X.n) (toleranceDen ε) X.n F.bits 0 ≤ _
  rw [tolerance_eq]
  have e : X.n+F.bits+0+2 ≤ s.card+E.bits+2 :=
    Nat.add_le_add_right (Nat.add_le_add (card_le_card sub) (restrict_bits _ sub)) _
  exact (hk X.n F.bits 0).trans (Nat.pow_le_pow_left e _)

end GridMW.WeightBits
