module

public import Guillotine.DPSplit

@[expose] public section

/-!
# A finite table with one entry per box

Each update materializes every entry of its level, reading the preceding
table. The only maximization is over the empty packing, the eligible
singletons, and the two stored child answers for each possible cut.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
namespace GridDP
variable {S T U V : Family} {w : Weights} {q : Box} {c : Cut} {a : Rect} {d : Bool}

abbrev Table := Finset (Box × Family)

/-- Read one answer, returning the empty family on a missing key. -/
def read (M : Table) (q : Box) : Family :=
  (M.filter (fun x => x.1 = q)).biUnion Prod.snd

def pair (M : Table) (q : Box) (c : Cut) : Family :=
  read M (low q c) ∪ read M (high q c)

def menu (S : Family) (q : Box) (M : Table) : Finset Family :=
  insert ∅ (((allowed S q).image (fun a => {a})) ∪ ((cuts S q).image (pair M q)))

def pick (w : Weights) (m : Finset Family) : Family :=
  if h : m.Nonempty then (m.exists_max_image (fun T => ∑ a ∈ T, w a) h).choose else ∅

/-- At a step indexed by n, append all boxes of level n to the table. -/
def run (S : Family) (w : Weights) : ℕ → Table
  | 0 => ∅
  | n+1 =>
    let prev := run S w n
    let layer := (grid S).filter fun q => level S q = n
    prev ∪ layer.image (fun q => (q,pick w (menu S q prev)))

def table (S : Family) (w : Weights) := run S w (4*S.card+1)

def answer (S : Family) (w : Weights) (q : Box) := read (table S w) q

variable {M : Table} {n : ℕ}

theorem empty_mem (S : Family) (q : Box) (M : Table) : ∅ ∈ menu S q M :=
  mem_insert_self _ _

theorem single_mem (M : Table) (h : a ∈ allowed S q) : {a} ∈ menu S q M :=
  mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ h))

theorem pair_mem (M : Table) (h : c ∈ cuts S q) : pair M q c ∈ menu S q M :=
  mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h))

theorem pick_ok (S : Family) (q : Box) (M : Table) (w : Weights) :
    pick w (menu S q M) ∈ menu S q M ∧
      ∀ T ∈ menu S q M, (∑ a ∈ T, w a) ≤ ∑ a ∈ pick w (menu S q M), w a := by
  have h : (menu S q M).Nonempty := ⟨_,empty_mem ..⟩
  rw [pick,dite_eq_left h]
  exact (exists_max_image _ _ h).choose_spec

/-- The value of the entry when the box is first processed. -/
def record (S : Family) (w : Weights) (q : Box) :=
  pick w (menu S q (run S w (level S q)))

theorem mem_run :
    (q,T) ∈ run S w n ↔ q ∈ grid S ∧ level S q < n ∧ T = record S w q := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    rw [mem_union,ih]
    constructor
    · rintro (⟨h,l,e⟩|h)
      · exact ⟨h,Nat.lt_succ_of_lt l,e⟩
      obtain ⟨b,hb,g⟩ := mem_image.mp h
      obtain ⟨m,i⟩ := mem_filter.mp hb
      have f : b = q := congrArg Prod.fst g
      subst b
      refine ⟨m,by omega,?_⟩
      rw [record,i]
      exact (congrArg Prod.snd g).symm
    · rintro ⟨h,l,e⟩
      by_cases k : level S q = n
      · right
        refine mem_image.mpr ⟨q,mem_filter.mpr ⟨h,k⟩,?_⟩
        rw [e,record,k]
      · exact Or.inl ⟨h,by omega,e⟩

theorem read_run (hq : q ∈ grid S) (l : level S q < n) :
    read (run S w n) q = record S w q := by
  ext a
  constructor
  · intro h
    obtain ⟨⟨b,T⟩,g,m⟩ := mem_biUnion.mp h
    obtain ⟨e,y⟩ := mem_filter.mp g
    change b = q at y
    subst b
    exact ((mem_run.mp e).2.2 : T = _ ) ▸ (show a ∈ T from m)
  · intro h
    have e : (q,record S w q) ∈ run S w n := mem_run.mpr ⟨hq,l,rfl⟩
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨e,rfl⟩,h⟩

theorem full_level (S : Family) (q : Box) : level S q < 4*S.card+1 :=
  Nat.lt_succ_of_le (cuts_card _ _)

theorem answer_record (w : Weights) (hq : q ∈ grid S) :
    answer S w q = record S w q :=
  read_run hq (full_level _ _)

/-- All cut children are present before the parent is processed. -/
theorem recurrence (w : Weights) (hq : q ∈ grid S) :
    answer S w q = pick w (menu S q (table S w)) := by
  have e : ((cuts S q).image (pair (run S w (level S q)) q)) =
      ((cuts S q).image (pair (table S w) q)) := by
    apply image_congr
    intro c hc
    obtain ⟨l,r⟩ := child_grid hq hc
    obtain ⟨x,y⟩ := child_level hc
    rw [pair,pair,read_run l x,read_run r y]
    exact congrArg₂ (· ∪ ·) (answer_record w l).symm (answer_record w r).symm
  rw [answer_record w hq,record,menu,menu,e]

theorem answer_mem (w : Weights) (hq : q ∈ grid S) :
    answer S w q ∈ menu S q (table S w) := by
  rw [recurrence w hq]
  exact (pick_ok ..).1

theorem answer_max (hq : q ∈ grid S) (h : T ∈ menu S q (table S w)) :
    (∑ a ∈ T, w a) ≤ ∑ a ∈ answer S w q, w a := by
  rw [recurrence w hq]
  exact (pick_ok ..).2 T h

theorem table_shape (S : Family) (w : Weights) :
    table S w = (grid S).image (fun q => (q,answer S w q)) := by
  ext ⟨q,T⟩
  rw [table,mem_run]
  constructor
  · rintro ⟨h,_,e⟩
    exact mem_image.mpr ⟨q,h,by rw [answer_record w h,e]⟩
  · intro h
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    have f : b = q := congrArg Prod.fst e
    subst b
    exact ⟨hb,full_level _ _,(congrArg Prod.snd e).symm.trans (answer_record w hb)⟩

theorem table_card (S : Family) (w : Weights) :
    (table S w).card ≤ (2*S.card)^4 := by
  rw [table_shape]
  exact card_image_le.trans (grid_card S)

theorem menu_card (S : Family) (q : Box) (M : Table) :
    (menu S q M).card ≤ 5*S.card+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  have x : (allowed S q).card ≤ S.card := card_filter_le _ _
  exact (Nat.add_le_add (card_image_le.trans x)
    (card_image_le.trans (cuts_card S q))).trans (by omega)

theorem total_menu_card (S : Family) (w : Weights) :
    (∑ q ∈ grid S, (menu S q (table S w)).card) ≤ (2*S.card)^4 * (5*S.card+1) := by
  calc
    _ ≤ ∑ _ ∈ grid S, (5*S.card+1) := sum_le_sum fun q _ => menu_card S q _
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (grid_card S)

end GridDP
end Guillotine
