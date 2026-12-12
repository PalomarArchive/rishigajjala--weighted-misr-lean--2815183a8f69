module

public import Upper.Frame

@[expose] public section

/-!
# Cached trials in both orientations

Each round retains two answers, one from each orientation. The count
carried by the solver is the number of global single-box updates across
all trials and all stages.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

def cachedTrials (A : Board) (f : Menu) : ℕ → Finset IDSet × ℕ
  | 0 => (∅,0)
  | r+1 =>
    let (previous,n) := cachedTrials A f r
    let (u,x) := cached A (A.trial r) f A.scale.D
    let (v,y) := cached A.turn (A.trial r) f A.scale.D
    (previous ∪ {readCache u A.outer,readCache v A.outer.turn},n+(x+y))

def cachedSolve (A : Board) (f : Menu) : IDSet × ℕ :=
  let (options,n) := cachedTrials A f A.scale.T
  (A.pick options,n)

variable {A : Board} {f : Menu}

lemma cached_trials_eq (g : A.grid A.outer) (locality : GridLocal f) (r : ℕ) :
    (cachedTrials A f r).1 =
      (range r).biUnion (fun i => {A.first f i,A.second f i}) := by
  induction r with
  | zero => simp [cachedTrials]
  | succ r ih =>
    have u := cached_correct A (A.trial r) locality A.scale.D A.outer g
    have v := cached_correct A.turn (A.trial r) locality A.scale.D A.outer.turn ⟨g.2,g.1⟩
    simp only [cachedTrials,ih,u,v,range_add_one,biUnion_insert]
    exact union_comm _ _

theorem cached_solve_eq (g : A.grid A.outer) (locality : GridLocal f) :
    (cachedSolve A f).1 = A.solve f := by
  simp only [cachedSolve,Board.solve,Board.results,cached_trials_eq g locality]

theorem cached_trials_updates (A : Board) (f : Menu) (r : ℕ) :
    (cachedTrials A f r).2 = r * A.scale.D * (A.boxes.card + A.turn.boxes.card) := by
  induction r with
  | zero => simp [cachedTrials]
  | succ r ih =>
    simp only [cachedTrials,ih,cached_updates]
    ring

theorem cached_solve_updates (A : Board) (f : Menu) :
    (cachedSolve A f).2 =
      A.scale.T * A.scale.D * (A.boxes.card + A.turn.boxes.card) :=
  cached_trials_updates _ _ _

def updateLimit (a : Scale) (n : ℕ) := a.T * a.D * (2*(2+2*n+n^2)^4)

theorem build_updates (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) (a : Scale) (f : Menu) :
    (cachedSolve (build s R w π a) f).2 ≤ updateLimit a s.card := by
  rw [cached_solve_updates,updateLimit,two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (build_boxes _ _ _ _ _)
    (build_turn_boxes _ _ _ _ _))

def cachedBoard (f : Menu) (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles)
    (w : MWISR.Values) (π : Atom → ℝ) :=
  cachedSolve (build s R w π (parameters (tolerance ε) s.card)) f

theorem cached_board_eq (l : LocalMethod) (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles)
    (w : MWISR.Values) (π : Atom → ℝ) :
    (cachedBoard (innerMenu l) ε s R w π).1 = runBoard (innerMenu l) ε s R w π :=
  cached_solve_eq (A := build s R w π (parameters (tolerance ε) s.card))
    ⟨lines_outer _ _ _ _ _,lines_outer _ _ _ _ _⟩ (inner_local l)

theorem cached_board_updates (f : Menu) (ε : ℝ) (s : IDSet) (R : MWISR.Rectangles)
    (w : MWISR.Values) (π : Atom → ℝ) :
    (cachedBoard f ε s R w π).2 ≤
      updateLimit (parameters (tolerance ε) s.card) s.card :=
  build_updates _ _ _ _ _ _

end GridMW
