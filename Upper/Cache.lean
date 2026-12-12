module

public import Upper.Local

@[expose] public section

/-!
# Bottom-up evaluation of the global table

A row of the table stores a finite list of keys and answers. We order
the boxes by decreasing subbox count and evaluate the tail first, so
proper subboxes are available at every update. The second component of
each evaluation counts calls to the single-entry update.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

abbrev Cache := List (Box × IDSet)

def readCache : Cache → Stage
  | [], _ => ∅
  | (P,I) :: xs, Q => if Q = P then I else readCache xs Q

def schedule (A : Board) : List Box :=
  A.boxes.toList.mergeSort (fun P Q => decide (A.size Q ≤ A.size P))

def step (A : Board) (B : Trial) (f : Menu) (j : ℕ) (old done : Cache) (Q : Box) :=
  A.pick (proposals A B f j (readCache old) Q (readCache done))

def evaluate (A : Board) (B : Trial) (f : Menu) (j : ℕ) (old : Cache) :
    List Box → Cache × ℕ
  | [] => ([],0)
  | Q :: qs =>
    let (done, n) := evaluate A B f j old qs
    let answer := step A B f j old done Q
    ((Q,answer) :: done,n+1)

def cached (A : Board) (B : Trial) (f : Menu) : ℕ → Cache × ℕ
  | 0 => ([],0)
  | j+1 =>
    let (old, n) := cached A B f j
    let (next, k) := evaluate A B f (j+1) old (schedule A)
    (next,n+k)

lemma schedule_length (A : Board) : (schedule A).length = A.boxes.card := by
  rw [schedule,List.length_mergeSort,length_toList]

lemma mem_schedule {A : Board} {P : Box} : P ∈ schedule A ↔ A.grid P := by
  rw [schedule,List.mem_mergeSort,mem_toList,is_box]

lemma schedule_sorted (A : Board) :
    (schedule A).Pairwise (fun P Q => A.size Q ≤ A.size P) := by
  have h := List.pairwise_mergeSort (le := fun P Q => decide (A.size Q ≤ A.size P))
    (fun _ _ _ x y => decide_eq_true ((of_decide_eq_true y).trans (of_decide_eq_true x)))
    (fun P Q => by simpa using le_total (A.size Q) (A.size P)) A.boxes.toList
  simpa [schedule] using h

lemma evaluate_updates (A : Board) (B : Trial) (f : Menu) (j : ℕ)
    (old : Cache) (L : List Box) :
    (evaluate A B f j old L).2 = L.length ∧
      (evaluate A B f j old L).1.length = L.length := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons Q L ih => simp [evaluate,ih]

theorem cached_updates (A : Board) (B : Trial) (f : Menu) (j : ℕ) :
    (cached A B f j).2 = j * A.boxes.card := by
  induction j with
  | zero => simp [cached]
  | succ j ih =>
    simp only [cached,ih,(evaluate_updates A B f (j+1) _ (schedule A)).1,
      schedule_length,Nat.succ_mul]

theorem cached_space (A : Board) (B : Trial) (f : Menu) (j : ℕ) :
    (cached A B f j).1.length ≤ A.boxes.card := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    simp only [cached,(evaluate_updates A B f (j+1) _ (schedule A)).2,
      schedule_length,le_refl]

namespace CacheProof

variable {A : Board} {B : Trial} {f : Menu} {j : ℕ} {old done : Cache}
  {target : Stage} {Q : Box} {L : List Box}

lemma step_ok (locality : GridLocal f) (agree : OnBoxes A (readCache old) target)
    (g : A.grid Q)
    (ready : ∀ P, A.grid P → A.size P < A.size Q →
      readCache done P = fill A B f j target P) :
    step A B f j old done Q = fill A B f j target Q := by
  rw [step,fill_eq,proposals,proposals,agree Q g,locality A B j Q _ _ agree]
  have eq : (A.splits Q).image (fun C => C.biUnion (readCache done)) =
      (A.splits Q).image (fun C => C.biUnion (below A Q (fill A B f j target))) := by
    apply image_congr
    intro C m
    refine biUnion_congr rfl ?_
    intro P p
    have small := subsize g m p
    rw [below,dite_eq_left small]
    exact ready P ((split_iff.mp m).2.2.1 P p) small
  rw [eq]

lemma evaluate_ok (locality : GridLocal f) (agree : OnBoxes A (readCache old) target)
    (grid : ∀ P ∈ L, A.grid P)
    (ord : L.Pairwise (fun P Q => A.size Q ≤ A.size P))
    (down : ∀ Q ∈ L, ∀ P, A.grid P → A.size P < A.size Q → P ∈ L) :
    ∀ Q ∈ L, readCache (evaluate A B f j old L).1 Q = fill A B f j target Q := by
  induction L with
  | nil => simp
  | cons Q L ih =>
    obtain ⟨le,sorted⟩ := List.pairwise_cons.mp ord
    have tail (R) (r : R ∈ L) (P) (g : A.grid P) (sm : A.size P < A.size R) :
        P ∈ L := by
      have m := down R (List.mem_cons_of_mem _ r) P g sm
      exact (List.mem_cons.mp m).resolve_left
        (fun e => (sm.trans_le (le R r)).ne (congrArg A.size e))
    have ok := ih (fun _ m => grid _ (List.mem_cons_of_mem _ m)) sorted tail
    have frame := grid Q (List.mem_cons_self)
    intro R r
    rw [evaluate]
    dsimp only
    rw [readCache]
    by_cases e : R = Q
    · rw [ite_eq_left e,e]
      apply step_ok locality agree frame
      intro P g sm
      have m := down Q List.mem_cons_self P g sm
      exact ok P ((List.mem_cons.mp m).resolve_left
        (fun h => sm.ne (congrArg A.size h)))
    · rw [ite_eq_right e]
      exact ok R ((List.mem_cons.mp r).resolve_left e)

end CacheProof

theorem cached_correct (A : Board) (B : Trial) {f : Menu} (locality : GridLocal f)
    (j : ℕ) : OnBoxes A (readCache (cached A B f j).1) (matrix A B f j) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro Q g
    rw [cached,matrix]
    exact CacheProof.evaluate_ok locality ih (fun _ m => mem_schedule.mp m)
      (schedule_sorted A) (fun _ _ _ p _ => mem_schedule.mpr p) Q (mem_schedule.mpr g)

theorem cached_inner (A : Board) (B : Trial) (l : LocalMethod) (j : ℕ)
    {Q : Box} (g : A.grid Q) :
    readCache (cached A B (innerMenu l) j).1 Q = matrix A B (innerMenu l) j Q :=
  cached_correct A B (inner_local l) j Q g

end GridMW
