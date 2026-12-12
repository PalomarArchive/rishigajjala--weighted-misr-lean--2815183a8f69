module

public import Upper.Solve
public import Upper.Scans

@[expose] public section

/-!
# The finite cached algorithm

Replacing recursion by the two-row table leaves the selected labels
unchanged. The bound below covers the number of global updates. The work
inside an update has separate bounds for the menu, split choices and local
grids. The LP and bit operations are not counted as table updates.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

def cachedRun (l : LocalMethod) (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles)
    (w : MWISR.Values) : IDSet × ℕ :=
  let t := positive s w
  if t.Nonempty then cachedBoard (innerMenu l) ε t R w (dualPrices t R w)
  else (∅,0)

def cachedAlgorithm (l : LocalMethod) : MWISR.Algorithm :=
  fun ε s R w => (cachedRun l ε s R w).1

theorem cached_eq (l : LocalMethod) : cachedAlgorithm l = runAll (innerMenu l) := by
  funext ε s R w
  unfold cachedAlgorithm cachedRun runAll withPrices
  dsimp only
  split
  · exact cached_board_eq _ _ _ _ _ _
  · rfl

theorem cached_guarantee (l : LocalMethod) (hf : LocalTheorem l) :
    MWISR.Approximation (cachedAlgorithm l) := by
  rw [cached_eq]
  exact guarantee (menu_correct l hf)

def totalUpdateLimit (α : ℝ) (n : ℕ) :=
  trials α * (overhead α + (Nat.clog 2 n + Nat.clog 2 (trials α))) *
    (2 * (2+2*n+n^2)^4)

lemma limit_mono {α : ℝ} {m n : ℕ} (le : m ≤ n) :
    updateLimit (parameters α m) m ≤ totalUpdateLimit α n := by
  have z : (parameters α m).D ≤ overhead α + (Nat.clog 2 n + Nat.clog 2 (trials α)) :=
    (scale_log m).trans (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.clog_mono_right _ le) _) _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ z)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) 2) (Nat.pow_le_pow_left le 2)) 4))

theorem cached_run_updates (l : LocalMethod) (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles)
    (w : MWISR.Values) :
    (cachedRun l ε s R w).2 ≤ totalUpdateLimit (tolerance ε) s.card := by
  unfold cachedRun
  dsimp only
  split
  · exact (cached_board_updates _ _ _ _ _ _).trans (limit_mono (card_filter_le _ _))
  · exact Nat.zero_le _

end GridMW
