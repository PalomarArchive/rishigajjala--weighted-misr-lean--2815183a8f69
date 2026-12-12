module

public import CoarseGrid.Greedy

@[expose] public section

/-!
# Choosing the cuts of a band

If m is the number of anchors strictly inside I, take the least exponent r
with m < D^r. For a nonleaf, choose every D^(r-1)-th anchor. There must
be at least one and fewer than D such cuts. A child needs a strictly
smaller exponent. Rank counts one additional level for a leaf.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild

structure Axis where
  G : Finset ℝ
  D : ℕ
  k : ℕ

namespace Axis

structure Fits (a : Axis) : Prop where
  branch : 2 ≤ a.D
  height : 0 < a.k
  size : a.G.card < a.D^(a.k-1)

def interior (a : Axis) (I : Span) := a.G.filter I.hit
def exponents (a : Axis) (I : Span) :=
  (range a.k).filter fun r => (a.interior I).card < a.D^r

def level (a : Axis) (I : Span) :=
  if h : (a.exponents I).Nonempty then (a.exponents I).min' h else a.k

def rank (a : Axis) (I : Span) := a.level I + 1
def step (a : Axis) (I : Span) := a.D^(a.level I - 1)

def lines (a : Axis) (I : Span) : Finset ℝ :=
  pick id (fun _ => 1) (a.step I) (a.interior I)

variable {a : Axis} {I J : Span} {r : ℕ}

lemma Fits.contains (h : a.Fits) (I : Span) : a.level I ∈ a.exponents I := by
  have k := h.height
  have ne : (a.exponents I).Nonempty :=
    ⟨a.k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
      lt_of_le_of_lt (card_filter_le _ _) h.size⟩⟩
  rw [level,dite_eq_left ne]
  exact min'_mem _ _

lemma min_level (inside : r < a.k) (bound : (a.interior I).card < a.D^r) :
    a.level I ≤ r := by
  have m : r ∈ a.exponents I := mem_filter.mpr ⟨mem_range.mpr inside,bound⟩
  rw [level,dite_eq_left (show (a.exponents I).Nonempty from ⟨_,m⟩)]
  exact min'_le _ _ m

lemma Fits.max_level (h : a.Fits) (I : Span) : a.level I < a.k :=
  mem_range.mp (mem_filter.mp (h.contains I)).1

lemma Fits.tall (h : a.Fits) (I : Span) : a.rank I ≤ a.k := h.max_level I

lemma Fits.strict (h : a.Fits) (I : Span) : (a.interior I).card < a.D^(a.level I) :=
  (mem_filter.mp (h.contains I)).2

lemma Fits.step_pos (h : a.Fits) (I : Span) : 0 < a.step I :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) h.branch) _

lemma level_pos (h : a.Fits) (cut : Stab a.G I) : 0 < a.level I := by
  have p := h.strict I
  have m : 0 < (a.interior I).card := card_pos.mpr (filter_nonempty_iff.mpr cut)
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,pow_zero] at p
  omega

lemma step_le (h : a.Fits) (cut : Stab a.G I) : a.step I ≤ (a.interior I).card := by
  have hi := h.max_level I
  have lo := level_pos h cut
  apply le_of_not_gt
  intro small
  have := min_level (a := a) (I := I) (r := a.level I - 1) (by omega) small
  omega

lemma Fits.accurate (h : a.Fits) (I : Span) :
    Accurate id (fun _ : ℝ => 1) (a.step I) (a.interior I) (a.lines I) :=
  pick_accurate (by exact_mod_cast h.step_pos I) (by simp)

lemma lines_ne (h : a.Fits) (cut : Stab a.G I) : (a.lines I).Nonempty := by
  apply pick_nonempty (by exact_mod_cast h.step_pos I) (by simp)
  simpa using (Nat.cast_le (α := ℝ)).mpr (step_le h cut)

lemma Fits.line_inside (h : a.Fits) {z : ℝ} (m : z ∈ a.lines I) :
    z ∈ a.G ∧ I.hit z := by
  have e : z ∈ a.interior I := by simpa using (h.accurate I).sub m
  exact mem_filter.mp e

lemma num_lines (h : a.Fits) (cut : Stab a.G I) : (a.lines I).card < a.D := by
  have bill : (a.lines I).card * a.step I ≤ (a.interior I).card := by
    have aux := (h.accurate I).count
    simp only [sum_const,nsmul_eq_mul,mul_one] at aux
    exact_mod_cast aux
  have eq : a.D^a.level I = a.D * a.step I := by
    unfold step
    rw [← pow_succ',Nat.sub_add_cancel (level_pos h cut)]
  have lt := h.strict I
  rw [eq] at lt
  exact Nat.lt_of_mul_lt_mul_right (bill.trans_lt lt)

lemma fewer (h : a.Fits) (fit : J.within I) (gap : ¬ Stab (a.lines I) J) :
    (a.interior J).card < a.step I := by
  have eq : ((a.interior I).filter fun z => J.hit (id z)) = a.interior J := by
    ext z
    simp only [interior,mem_filter,id_eq]
    exact ⟨fun ⟨⟨m,_⟩,e⟩ => ⟨m,e⟩,fun ⟨m,e⟩ => ⟨⟨m,shup fit e⟩,e⟩⟩
  have aux := (h.accurate I).gap J gap
  rw [eq] at aux
  simpa using aux

lemma descends (h : a.Fits) (cut : Stab a.G I) (fit : J.within I)
    (gap : ¬ Stab (a.lines I) J) : a.rank J < a.rank I := by
  have lo := level_pos h cut
  have hi := h.max_level I
  have small := min_level (a := a) (I := J) (r := a.level I - 1) (by omega)
    (fewer h fit gap)
  unfold rank
  omega

end Axis
end GridMW.CoarseBuild
