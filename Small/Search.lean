module

public import Small.Base
public import Small.Join
public import Small.Plan

@[expose] public section

/-!
# Bounded-depth search

Every level includes the base guesses. For each trial, recurse separately
on the connected components of the survivors and combine their answers.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

def survivors (B : Problem) (V : Ids) (T : Finset Box) : Ids :=
  V.filter fun i => Survives T (B.rect i)

def parts (B : Problem) (V : Ids) (T : Finset Box) : List Ids :=
  components B (survivors B V T)

variable {B : Problem} {C U V : Ids} {T : Finset Box}
  {p : Plan B} {f : Layer.Solver} {J : ℕ}

theorem parts_apart (B : Problem) (V : Ids) (T : Finset Box) :
    (parts B V T).Pairwise (Separate B) := components_apart _ _

theorem parts_cover (B : Problem) (V : Ids) (T : Finset Box) :
    cover (parts B V T) = survivors B V T := cover_components _ _

theorem parts_sub (B : Problem) (V : Ids) (T : Finset Box) :
    cover (parts B V T) ⊆ V := (parts_cover _ _ _).le.trans (filter_subset _ _)

theorem part_sub (h : C ∈ parts B V T) : C ⊆ V :=
  (component h).sub.trans (filter_subset _ _)

theorem parts_length (B : Problem) (V : Ids) (T : Finset Box) :
    (parts B V T).length ≤ V.card := (components_length _ _).trans (card_filter_le _ _)

def extend (p : Plan B) (f : Layer.Solver) (V : Ids) : Finset Ids :=
  base B p.grid V ∪ p.menu.biUnion fun T => combine B f (parts B V T)

def search (p : Plan B) : ℕ → Layer.Solver
  | 0 => fun V => Layer.retain B.w (base B p.grid V)
  | n+1 =>
    let prev := search p n
    fun V => Layer.retain B.w (extend p prev V)

theorem extend_legal (p : Plan B) (leg : ∀ V, Legal B V (f V)) (V : Ids) :
    Legal B V (extend p f V) := by
  intro I hi
  rcases mem_union.mp hi with m | m
  · exact base_legal V p.board I m
  obtain ⟨T,_,e⟩ := mem_biUnion.mp m
  exact ((combine_legal leg (parts_apart B V T)).sub (parts_sub B V T)) I e

theorem search_legal (p : Plan B) (n : ℕ) (V : Ids) : Legal B V (search p n V) := by
  induction n generalizing V with
  | zero => exact legal_retain (base_legal _ p.board)
  | succ n ih => exact legal_retain (extend_legal p ih _)

theorem search_card (p : Plan B) (n : ℕ) (s : V ⊆ U)
    (b : ∀ i ∈ U, ∀ q, B.w q i ≤ J) :
    (search p n V).card ≤ (U.card * J + 1)^2 := by
  cases n with
  | zero => exact ((base_legal _ p.board).sub s).retain_card b
  | succ n => exact ((extend_legal p (search_legal p n) _).sub s).retain_card b

theorem extend_card (p : Plan B) (leg : ∀ V, Legal B V (f V)) (s : V ⊆ U)
    (b : ∀ i ∈ U, ∀ q, B.w q i ≤ J) :
    (extend p f V).card ≤ V.card + 1 + p.menu.card * (U.card * J + 1)^2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add (base_card _ _ _) (card_biUnion_le.trans ?_))
  exact sum_le_card_nsmul p.menu _ _ fun T _ =>
    combine_card leg (parts_apart _ _ _) ((parts_sub B V T).trans s) b

/-- Recursive call count for direct evaluation, without reuse between trials. -/
def calls (p : Plan B) : ℕ → Ids → ℕ
  | 0 => fun _ => 1
  | n+1 =>
    let prev := calls p n
    fun V => 1 + ∑ T ∈ p.menu, ∑ C ∈ (parts B V T).toFinset, prev C

theorem calls_bound (p : Plan B) (n : ℕ) (s : V ⊆ U) :
    calls p n V ≤ (1 + p.menu.card * U.card)^n := by
  induction n generalizing V with
  | zero => simp [calls]
  | succ n ih =>
    let Z := (1 + p.menu.card * U.card)^n
    have inner (T : Finset Box) :
        (∑ C ∈ (parts B V T).toFinset, calls p n C) ≤ U.card * Z := by
      have size := (List.toFinset_card_le (l := parts B V T)).trans
        ((parts_length B V T).trans (card_le_card s))
      refine (sum_le_card_nsmul _ _ Z ?_).trans (Nat.mul_le_mul_right _ size)
      intro C hc
      exact ih ((part_sub (List.mem_toFinset.mp hc)).trans s)
    rw [calls,pow_succ',Nat.add_mul,one_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.one_le_pow _ _ (by omega))
      (sum_le_card_nsmul _ _ _ (fun T _ => inner T))

end Short
