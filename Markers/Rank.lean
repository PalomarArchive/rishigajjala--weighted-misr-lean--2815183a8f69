module

public import Markers.Dual

@[expose] public section

open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

/-! Replace a real endpoint by its order among the distinct endpoints.
A closed [l,r] becomes the open (4 rank(l),4 rank(r)+2). The odd
coordinate 4 rank(p)+1 represents a point p. -/

variable {s : MWISR.Family} {R : MWISR.Rectangles} {w : MWISR.Values}
  {i j : ℕ} {u : Atom} {a : Scale}

def endpoints (s : IDSet) (f : ℕ → MWISR.Seg) :=
  s.image (fun i => (f i).lo) ∪ s.image (fun i => (f i).hi)

def marker (X : Finset ℝ) (p : ℝ) : ℝ :=
  4 * ((X.filter (· < p)).card : ℝ) + 1

variable {X : Finset ℝ} {x y : ℝ} {I J : MWISR.Seg}

lemma mark_mono (X : Finset ℝ) (h : x ≤ y) : marker X x ≤ marker X y := by
  have a := card_le_card (show X.filter (· < x) ⊆ X.filter (· < y) from
    fun _ hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, lt_of_lt_of_le (mem_filter.mp hm).2 h⟩)
  unfold marker
  gcongr

lemma mark_sep (m : x ∈ X) (h : x < y) : marker X x + 4 ≤ marker X y := by
  have a : (X.filter (· < x)).card < (X.filter (· < y)).card := by
    refine card_lt_card ⟨?_,?_⟩
    · intro z hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1,lt_trans (mem_filter.mp hm).2 h⟩
    · intro k
      exact lt_irrefl x (mem_filter.mp (k (mem_filter.mpr ⟨m,h⟩))).2
  have b : ((X.filter (· < x)).card : ℝ) + 1 ≤ (X.filter (· < y)).card :=
    by exact_mod_cast Nat.succ_le_of_lt a
  unfold marker
  linarith

def opened (X : Finset ℝ) (I : MWISR.Seg) : Span :=
  ⟨marker X I.lo - 1, marker X I.hi + 1, by linarith [mark_mono X I.good]⟩

def frame (X : Finset ℝ) : Span :=
  ⟨-1,4 * (X.card:ℝ) + 3, by
    have : 0 ≤ (X.card:ℝ) := by positivity
    linarith⟩

lemma opened_fit (X : Finset ℝ) (I : MWISR.Seg) : (opened X I).within (frame X) := by
  have h : ((X.filter (· < I.hi)).card : ℝ) ≤ X.card :=
    by exact_mod_cast card_filter_le _ _
  simp only [Span.within,opened,frame,marker]
  constructor
  · have : 0 ≤ ((X.filter (· < I.lo)).card : ℝ) := by positivity
    linarith
  · linarith

lemma opened_hit (X : Finset ℝ) (h : I.Hit x) : (opened X I).hit (marker X x) :=
  ⟨sub_lt_self _ zero_lt_one |>.trans_le (mark_mono X h.1),
    (mark_mono X h.2).trans_lt (lt_add_one _)⟩

lemma back_lo (m : I.hi ∈ X) (a : (opened X I).hit x) (b : (opened X J).hit x) :
    J.lo ≤ I.hi := by
  by_contra! h
  have e := mark_sep m h
  have p : x < marker X I.hi + 1 := a.2
  have q : marker X J.lo - 1 < x := b.1
  linarith

lemma back_hit (m : I.hi ∈ X) (n : J.hi ∈ X)
    (a : (opened X I).hit x) (b : (opened X J).hit x) :
    ∃ p, I.Hit p ∧ J.Hit p := by
  exact ⟨max I.lo J.lo,⟨le_max_left _ _,max_le I.good (back_lo m a b)⟩,
    le_max_right _ _,max_le (back_lo n b a) J.good⟩

def Xends (s : IDSet) (R : MWISR.Rectangles) := endpoints s (fun i => (R i).X)
def Yends (s : IDSet) (R : MWISR.Rectangles) := endpoints s (fun i => (R i).Y)

def encode (s : IDSet) (R : MWISR.Rectangles) (i : ℕ) : Box :=
  ⟨opened (Xends s R) (R i).X,opened (Yends s R) (R i).Y⟩

lemma forward (s : IDSet) {p : MWISR.Point} (h : (R i).Hit p) :
    (encode s R i).hit (marker (Xends s R) p.1) (marker (Yends s R) p.2) :=
  ⟨opened_hit _ h.1,opened_hit _ h.2⟩

lemma encoded_meets (hi : i ∈ s) (hj : j ∈ s) :
    (encode s R i).meets (encode s R j) ↔ (R i).Meets (R j) := by
  constructor
  · rintro ⟨x,y,h,k⟩
    have endmem (f : ℕ → MWISR.Seg) {t} (m : t ∈ s) : (f t).hi ∈ endpoints s f :=
      mem_union_right _ (mem_image_of_mem _ m)
    obtain ⟨p,ip,jp⟩ := back_hit (endmem (fun t => (R t).X) hi)
      (endmem (fun t => (R t).X) hj) h.1 k.1
    obtain ⟨q,iq,jq⟩ := back_hit (endmem (fun t => (R t).Y) hi)
      (endmem (fun t => (R t).Y) hj) h.2 k.2
    exact ⟨(p,q),⟨ip,iq⟩,jp,jq⟩
  · rintro ⟨p,h,k⟩
    exact ⟨_,_,forward s h,forward s k⟩

end GridMW
