module

public import Growth.Solution

@[expose] public section

/-!
# Charging the actual table updates

This instrumentation uses the same split and menu update as the cached
solver. It computes each charge from the previous table supplied to that
update. It never reconstructs a table to measure a single entry.

The proof identifies the accumulated enumeration count exactly with the
sum in Growth.enumerated. The accounting unit is an enumerated object.
-/
open Classical Finset GridMW CutCount
noncomputable section
namespace Growth

namespace Trace

def fee (A : Board) (B : Trial) (j : ℕ) (Q : Box) (old : Cache) :=
  1 + (A.splits Q).card +
    if Small A B j Q then
      coarseChecks A B j Q +
        localCharge ⟨A,B,j,Q,readCache old,coarseGrid A B j Q⟩
    else 0

def row (A : Board) (B : Trial) (j : ℕ) (old : Cache) : List Box → Cache × ℕ
  | [] => ([],0)
  | Q :: qs =>
    let (done,n) := row A B j old qs
    let answer := step A B MWISR.menu j old done Q
    ((Q,answer) :: done,fee A B j Q old + n)

def table (A : Board) (B : Trial) : ℕ → Cache × ℕ
  | 0 => ([],0)
  | j+1 =>
    let (old,n) := table A B j
    let (next,k) := row A B (j+1) old (schedule A)
    (next,n+k)

def trials (A : Board) : ℕ → Finset IDSet × ℕ
  | 0 => (∅,0)
  | r+1 =>
    let (previous,n) := trials A r
    let (u,x) := table A (A.trial r) A.scale.D
    let (v,y) := table A.turn (A.trial r) A.scale.D
    (previous ∪ {readCache u A.outer,readCache v A.outer.turn},n+(x+y))

def solve (A : Board) : IDSet × ℕ :=
  let (options,n) := trials A A.scale.T
  (A.pick options,A.cloud.atoms.card+n)

lemma row_eq (A : Board) (B : Trial) (j : ℕ) (old : Cache) (L : List Box)
    (nodup : L.Nodup) :
    row A B j old L = ((evaluate A B MWISR.menu j old L).1,
      ∑ Q ∈ L.toFinset, fee A B j Q old) := by
  induction L with
  | nil => simp [row,evaluate]
  | cons Q L ih =>
    obtain ⟨fresh,ok⟩ := List.nodup_cons.mp nodup
    have miss : Q ∉ L.toFinset := fun m => fresh (List.mem_toFinset.mp m)
    rw [row,ih ok,evaluate,List.toFinset_cons,sum_insert miss]

lemma schedule_eq (A : Board) :
    (schedule A).Nodup ∧ (schedule A).toFinset = A.boxes := by
  constructor
  · exact (List.mergeSort_perm A.boxes.toList _).symm.nodup (nodup_toList _)
  · ext Q
    rw [List.mem_toFinset,mem_schedule,is_box]

lemma fee_eq (A : Board) (B : Trial) (j : ℕ) (Q : Box) :
    fee A B (j+1) Q (cached A B MWISR.menu j).1 = boxCharge A B (j+1) Q :=
  rfl

lemma table_eq (A : Board) (B : Trial) (j : ℕ) :
    table A B j = ((cached A B MWISR.menu j).1,
      ∑ k ∈ range j, ∑ Q ∈ A.boxes, boxCharge A B (k+1) Q) := by
  induction j with
  | zero => simp [table,cached]
  | succ j ih =>
    obtain ⟨nodup,keys⟩ := schedule_eq A
    simp only [table,ih,row_eq _ _ _ _ _ nodup,keys,fee_eq,cached,sum_range_succ]

lemma trials_eq (A : Board) (r : ℕ) :
    trials A r = ((cachedTrials A MWISR.menu r).1,
      ∑ i ∈ range r, (passCharge A (A.trial i) + passCharge A.turn (A.trial i))) := by
  induction r with
  | zero => simp [trials,cachedTrials]
  | succ r ih =>
    simp only [trials,ih,table_eq,cachedTrials,sum_range_succ,passCharge]
    rfl

theorem solve_eq (A : Board) :
    solve A = ((cachedSolve A MWISR.menu).1,A.cloud.atoms.card + both A) := by
  rw [solve,trials_eq]
  rfl

end Trace

def traced (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) : IDSet × ℕ :=
  let t := positive s w
  if t.Nonempty then
    Trace.solve (build t R w (dualPrices t R w) (parameters (tolerance ε) t.card))
  else (∅,0)

theorem traced_eq (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) :
    traced ε s R w = (MWISR.algorithm ε s R w,enumerated ε s R w) := by
  rw [← same_program]
  unfold traced cachedAlgorithm cachedRun enumerated
  dsimp only
  split
  · exact Trace.solve_eq _
  · rfl

theorem traced_polynomial (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values),
      (traced ε s R w).2 ≤ (s.card+2)^k := by
  obtain ⟨k,h⟩ := polynomial ε he
  exact ⟨k,fun s R w => by rw [traced_eq]; exact h s R w⟩

end Growth
