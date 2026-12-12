module

public import Markers.Rank
public import Markers.Tuning
public import Global.Solution

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

variable {s : MWISR.Family} {R : MWISR.Rectangles} {w : MWISR.Values}
  {i j : ℕ} {u : Atom} {a : Scale}
variable {π : Atom → ℝ} {F : IDSet}

def marks (s : IDSet) (R : MWISR.Rectangles) (π : Atom → ℝ) : Cloud :=
  ⟨rows s R, fun u => marker (Xends s R) (witness s R u).1,
    fun u => marker (Yends s R) (witness s R u).2,π⟩

def linesOn (s : IDSet) (H : Span) (f : ℕ → Span) (V : Finset Atom) (z : Atom → ℝ) :=
  insert H.lo (insert H.hi
    ((s.image (fun i => (f i).lo) ∪ s.image (fun i => (f i).hi)) ∪ V.image z))

def build (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) (a : Scale) : Board :=
  let H := frame (Xends s R)
  let V := frame (Yends s R)
  let M := marks s R π
  ⟨s,encode s R,w,
    linesOn s H (fun i => (encode s R i).X) M.atoms M.x,
    linesOn s V (fun i => (encode s R i).Y) M.atoms M.y,
    ⟨H,V⟩,M,a⟩

lemma lines_end (H : Span) (f : ℕ → Span) (V : Finset Atom) (z : Atom → ℝ) (mi : i ∈ s) :
    Ends (linesOn s H f V z) (f i) := by
  constructor
  · exact mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ mi))))
  · exact mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ mi))))

lemma lines_outer (s : IDSet) (H : Span) (f : ℕ → Span) (V : Finset Atom) (z : Atom → ℝ) :
    Ends (linesOn s H f V z) H :=
  ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩

lemma lines_hit (s : IDSet) (H : Span) (f : ℕ → Span) (V : Finset Atom) (z : Atom → ℝ)
    (m : u ∈ V) : z u ∈ linesOn s H f V z :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ m)))

lemma priced (m : u ∈ rows s R) (h : i ∈ u) :
    u ∈ (marks s R π).inside (encode s R i) := by
  rw [← witness_spec m] at h
  exact mem_filter.mpr ⟨m,forward s (mem_filter.mp h).2⟩

theorem build_valid_prices (ha : a.Valid s.card) (hp : ∀ i ∈ s, 0 < w i)
    (nonneg : ∀ u ∈ rows s R, 0 ≤ π u)
    (cover : ∀ i ∈ s, w i ≤ ∑ u ∈ rows s R with i ∈ u, π u) : (build s R w π a).Valid := by
  refine ⟨ha,hp,?_,⟨lines_outer _ _ _ _ _,lines_outer _ _ _ _ _⟩,nonneg,?_,?_⟩
  · intro i mi
    exact ⟨⟨opened_fit _ _,opened_fit _ _⟩,lines_end _ _ _ _ mi,lines_end _ _ _ _ mi⟩
  · intro u m
    exact ⟨lines_hit _ _ _ _ _ m,lines_hit _ _ _ _ _ m⟩
  · intro i mi
    apply (cover i mi).trans
    exact sum_le_sum_of_subset_of_nonneg (fun u h =>
      priced (mem_filter.mp h).1 (mem_filter.mp h).2)
      (fun u h _ => nonneg u (mem_filter.mp h).1)

theorem build_valid (ha : a.Valid s.card) (hp : ∀ i ∈ s, 0 < w i)
    (d : Dual s R w π) : (build s R w π a).Valid :=
  build_valid_prices ha hp d.nonneg d.cover

theorem build_packing :
    (build s R w π a).Packing F (build s R w π a).outer ↔ F ∈ MWISR.packings s R := by
  constructor
  · intro h
    refine mem_filter.mpr ⟨mem_powerset.mpr h.sub,?_⟩
    intro i mi j mj ne k
    exact ne (h.disjoint i mi j mj ((encoded_meets (h.sub mi) (h.sub mj)).mpr k))
  · intro h
    obtain ⟨m,ind⟩ := mem_filter.mp h
    have sub := mem_powerset.mp m
    refine ⟨sub,fun _ _ => ⟨opened_fit _ _,opened_fit _ _⟩,?_⟩
    intro i mi j mj k
    by_contra n
    exact ind i mi j mj n ((encoded_meets (sub mi) (sub mj)).mp k)

lemma line_count (s : IDSet) (H : Span) (f : ℕ → Span) (z : Atom → ℝ)
    (R : MWISR.Rectangles) :
    (linesOn s H f (rows s R) z).card ≤ 2 + 2*s.card + s.card^2 := by
  rw [show 2 + 2*s.card + s.card^2 = (2*s.card + s.card^2)+1+1 by omega]
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_union_le _ _).trans ?_
  have l : (s.image (fun i => (f i).lo) ∪ s.image (fun i => (f i).hi)).card ≤
      s.card+s.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have r : ((rows s R).image z).card ≤ s.card^2 :=
    card_image_le.trans (rows_card _ _)
  omega

end GridMW
