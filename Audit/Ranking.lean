module

public import Audit.Minimal
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
Rank the sides of closed rectangles as in Section 1.4. Any priorities
for ties between two starts or two ends give the same cutting tests.
The priority can depend on the axis and on the kind of endpoint.
-/
noncomputable section
namespace Article.Ranking
open Finset Convention Rule
open scoped Classical
set_option autoImplicit false

abbrev Side := ℕ × Bool
abbrev Priority := Bool → Side → ℕ
def events (F : Family) := F.ids ×ˢ (univ : Finset Bool)
def key (F : Family) (p : Priority) (d : Bool) (x : Side) :=
  toLex ((if x.2 then endAt else startAt) d (F.box x.1),
    toLex (if x.2 then (1:ℕ) else 0, p d x))
def rank (F : Family) (p : Priority) (d : Bool) (x : Side) : ℕ :=
  ((events F).filter fun y => key F p d y < key F p d x).card

variable {F : Family} {p : Priority} {d : Bool} {i j : ℕ} {x y : Side} {U : Labels}

lemma rank_lt (hx : x.1 ∈ F.ids) (h : key F p d x < key F p d y) :
    rank F p d x < rank F p d y := by
  apply card_lt_card
  have sub : (events F).filter (fun z => key F p d z < key F p d x) ⊆
      (events F).filter (fun z => key F p d z < key F p d y) := by
    intro z hz
    obtain ⟨m,t⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,t.trans h⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,h⟩,
      fun t => (lt_irrefl _) (mem_filter.mp t).2⟩

lemma start_end (hi : i ∈ F.ids) (h : startAt d (F.box i) ≤ endAt d (F.box j)) :
    rank F p d (i,false) < rank F p d (j,true) := by
  apply rank_lt hi
  simp only [key,Prod.Lex.toLex_lt_toLex,Bool.false_eq_true,ite_false,ite_true]
  exact h.lt_or_eq.imp_right fun a => ⟨a,.inl (by decide)⟩

lemma end_start (hi : i ∈ F.ids) (h : endAt d (F.box i) < startAt d (F.box j)) :
    rank F p d (i,true) < rank F p d (j,false) := by
  apply rank_lt hi
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

lemma length (hi : i ∈ F.ids) :
    rank F p d (i,false) < rank F p d (i,true) := by
  apply start_end hi
  cases d
  · exact (F.box i).orderY
  · exact (F.box i).orderX

def ranked (F : Family) (p : Priority) : Family :=
  ⟨F.ids, fun i hi =>
    ⟨rank F p true (i,false),rank F p true (i,true),
     rank F p false (i,false),rank F p false (i,true),
     Nat.cast_le.mpr (length hi).le,Nat.cast_le.mpr (length hi).le⟩⟩

lemma value_end (hi : i ∈ F.ids) :
    endAt d ((ranked F p).box i) = rank F p d (i,true) := by
  cases d <;> simp [Family.box,ranked,hi,endAt]

lemma value_start (hi : i ∈ F.ids) :
    startAt d ((ranked F p).box i) = rank F p d (i,false) := by
  cases d <;> simp [Family.box,ranked,hi,startAt]

theorem tests (p : Priority) (d : Bool) (hi : i ∈ F.ids) (hj : j ∈ F.ids) (r : Rule) :
    before r (endAt d ((ranked F p).box i)) (startAt d ((ranked F p).box j)) ↔
      endAt d (F.box i) < startAt d (F.box j) := by
  rw [value_end hi,value_start hj]
  constructor
  · intro h
    by_contra! q
    have z : (rank F p d (j,false) : ℝ) < rank F p d (i,true) := Nat.cast_lt.mpr (start_end hj q)
    cases r
    · exact z.asymm h
    · exact z.not_ge h
  · intro h
    have z : (rank F p d (i,true) : ℝ) < rank F p d (j,false) := Nat.cast_lt.mpr (end_start hi h)
    cases r
    · exact z
    · exact z.le

lemma pack (p : Priority) (m : U ⊆ F.ids) :
    Packing closed (ranked F p) U ↔ Packing closed F U := by
  have iff (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ U) :
      Apart closed ((ranked F p).box i) ((ranked F p).box j) ↔
      Apart closed (F.box i) (F.box j) :=
    or_congr (or_congr (tests p true (m hi) (m hj) gap) (tests p true (m hj) (m hi) gap))
      (or_congr (tests p false (m hi) (m hj) gap) (tests p false (m hj) (m hi) gap))
  exact ⟨fun h => ⟨m,fun i a j b n => (iff i a j b).mp (h.2 i a j b n)⟩,
    fun h => ⟨m,fun i a j b n => (iff i a j b).mpr (h.2 i a j b n)⟩⟩

theorem cuts (p : Priority) (m : U ⊆ F.ids) (r : Rule) :
    Slices r (ranked F p) U ↔ Slices gap F U := by
  constructor
  · intro t
    induction t with
    | leaf a => exact .leaf a
    | @cut A B d a b dis s _ _ l h =>
      have u := subset_union_left.trans m
      have v := subset_union_right.trans m
      exact .cut d a b dis (fun i x j y => (tests p d (u x) (v y) r).mp (s i x j y))
        (l u) (h v)
  · intro t
    induction t with
    | leaf a => exact .leaf a
    | @cut A B d a b dis s _ _ l h =>
      have u := subset_union_left.trans m
      have v := subset_union_right.trans m
      exact .cut d a b dis (fun i x j y => (tests p d (u x) (v y) r).mpr (s i x j y))
        (l u) (h v)

theorem score (F : Family) (p : Priority) (r : Rule) (w : Weights F) :
    OPTg closed r (ranked F p) w = OPTg closed gap F w := by
  obtain ⟨A,q,t,e⟩ := attain_optg closed (ranked F p) w (r := r)
  obtain ⟨B,s,z,u⟩ := attain_optg closed F w (r := gap)
  exact le_antisymm
    (e.trans_le (le_optg ((pack (F := F) p q.1).mp q) ((cuts (F := F) p q.1 r).mp t) w))
    (u.trans_le (le_optg ((pack p s.1).mpr s) ((cuts p s.1 r).mpr z) (F := ranked F p) w))

theorem example_score (p : Priority) :
    OPTg closed boundary (ranked Tie.frame p) (ones Tie.frame) = 3 ∧
    OPTg closed boundary Tie.frame (ones Tie.frame) = 4 := by
  rw [score]
  exact ⟨Tie.different_optima.2.2.1,Tie.different_optima.2.1⟩

end Article.Ranking
