module

public import MWISR.Base

@[expose] public section

/-!
Finite weighted counts, aligned cells, and the binary search used by the labels.
All counts in this module and the other geometry modules are natural numbers.
-/
noncomputable section
open Classical Finset
namespace MWISR.Geo

variable {s u v t : Family} {m : Mass}

theorem sum_sub (m : Mass) (h : ∀ i ∈ u, i ∈ v) :
    (∑ i ∈ u, m i) ≤ ∑ i ∈ v, m i :=
  sum_le_sum_of_subset (fun {i} hi => h i hi)

theorem sum_cover (m : Mass) (h : ∀ i ∈ u, i ∈ v ∨ i ∈ t) :
    (∑ i ∈ u, m i) ≤ (∑ i ∈ v, m i) + ∑ i ∈ t, m i := by
  refine (sum_sub (v := v ∪ t) m fun i hi => mem_union.mpr (h i hi)).trans ?_
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

theorem sum_extra (m : Mass) {i : ℕ} (hi : i ∈ v) (ho : i ∉ u)
    (h : ∀ j ∈ u, j ∈ v) :
    m i + (∑ j ∈ u, m j) ≤ ∑ j ∈ v, m j := by
  rw [← sum_insert ho]
  exact sum_sub m fun j hj => (mem_insert.mp hj).elim (fun e => e.symm ▸ hi) (h j)

theorem hit_lo (I : Seg) : I.Hit I.lo := ⟨le_rfl, I.good⟩
theorem hit_hi (I : Seg) : I.Hit I.hi := ⟨I.good, le_rfl⟩

theorem hits_of_span {I J : Seg} {x : ℝ} (h : I.Spans J) (hx : J.Hit x) :
    I.Hit x :=
  ⟨h.1.le.trans hx.1, hx.2.trans h.2.le⟩

theorem spans_trans {I J K : Seg} (h : I.Spans J) (h' : J.Spans K) :
    I.Spans K :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def Cell (a W l : ℕ) : Prop := a ≤ l ∧ l < a+W

def start (W l : ℕ) := W * (l / W)

theorem start_dvd (W l : ℕ) : W ∣ start W l := dvd_mul_right _ _

theorem in_start {W : ℕ} (hW : 0 < W) (l : ℕ) : Cell (start W l) W l := by
  constructor
  · exact Nat.mul_div_le _ _
  · unfold start
    simpa [mul_add] using Nat.lt_mul_div_succ l hW

theorem cell_unique {a b W l : ℕ} (ha : W ∣ a) (hb : W ∣ b)
    (h : Cell a W l) (g : Cell b W l) : a = b := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  rcases lt_trichotomy p q with hp | hp | hp
  · have hle := Nat.mul_le_mul_left W (show p+1 ≤ q from hp)
    rw [mul_add, mul_one] at hle
    exact False.elim ((not_le.mpr h.2) (hle.trans g.1))
  · rw [hp]
  · have hle := Nat.mul_le_mul_left W (show q+1 ≤ p from hp)
    rw [mul_add, mul_one] at hle
    exact False.elim ((not_le.mpr g.2) (hle.trans h.1))

theorem two_cells {l : ℕ → ℕ} {W z c : ℕ} (hW : 0 < W)
    (h : ∀ i ∈ u, Cell z W (l i))
    (hcell : ∀ a : ℕ, W ∣ a → (∑ i ∈ u with Cell a W (l i), m i) ≤ c) :
    (∑ i ∈ u, m i) ≤ c+c := by
  let a := start W z
  have da : W ∣ a := start_dvd _ _
  have db : W ∣ a+W := dvd_add da (dvd_refl _)
  refine le_trans (sum_cover m ?_) (Nat.add_le_add (hcell a da) (hcell (a+W) db))
  intro i hi
  have hz : Cell a W z := in_start hW _
  have hl := h i hi
  simp only [mem_filter, hi, true_and]
  unfold Cell at *
  omega

theorem scale_info {L W : ℕ} (h : W ∈ scales L) :
    ∃ k : ℕ, k ≤ L ∧ W = 4^k := by
  obtain ⟨k,hk,e⟩ := mem_image.mp h
  exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), e.symm⟩

theorem scale_pos {L W : ℕ} (h : W ∈ scales L) : 0 < W := by
  obtain ⟨k,_,rfl⟩ := scale_info h
  positivity

theorem scale_one (L : ℕ) : 1 ∈ scales L :=
  mem_image.mpr ⟨0, mem_range.mpr (by omega), pow_zero _⟩

theorem pow_four (k : ℕ) : (4 : ℕ)^k = 2^(2*k) := by
  rw [pow_mul]
  rfl

/-! A search at a cell of width 2^n counts from zero at every midpoint. -/
def search (d : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a =>
    if a+2^n ≤ d (a+2^n) then search d n (a+2^n) else search d n a

theorem search_range (d : ℕ → ℕ) (n a : ℕ) :
    Cell a (2^n) (search d n a) := by
  induction n generalizing a with
  | zero => simp [search, Cell]
  | succ n ih =>
    rw [search, pow_succ]
    have h := ih (a+2^n)
    have g := ih a
    unfold Cell at *
    split <;> omega

theorem search_mono {d f : ℕ → ℕ} (h : ∀ k, d k ≤ f k) (n a : ℕ) :
    search d n a ≤ search f n a := by
  induction n generalizing a with
  | zero => simp [search]
  | succ n ih =>
    rw [search, search]
    split
    next hd =>
      rw [ite_eq_left (hd.trans (h _))]
      exact ih _
    next hd =>
      split
      · exact (search_range d n a).2.le.trans (search_range f n (a+2^n)).1
      · exact ih _

/-- The search inherits both endpoint tests on every aligned cell containing
its final label. In particular the result does not require monotonicity of
the truth values of the midpoint tests. -/
theorem search_cell {d : ℕ → ℕ} {n a : ℕ}
    (ha : 2^n ∣ a) (hlo : a ≤ d a) (hhi : d (a+2^n) < a+2^n)
    {w b : ℕ} (hw : w ≤ n) (hb : 2^w ∣ b)
    (hl : Cell b (2^w) (search d n a)) :
    b ≤ d b ∧ d (b+2^w) < b+2^w := by
  induction n generalizing a with
  | zero =>
    have he : w = 0 := by omega
    subst w
    obtain rfl := cell_unique ha hb (search_range d 0 a) hl
    exact ⟨hlo, hhi⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hw with he | hlt
    · subst w
      obtain rfl := cell_unique ha hb (search_range d (n+1) a) hl
      exact ⟨hlo, hhi⟩
    have hsmall := (Nat.pow_dvd_pow 2 (Nat.le_succ n)).trans ha
    rw [search] at hl
    split at hl
    next ht =>
      have e : a+2^n+2^n = a+2^(n+1) := by rw [pow_succ]; omega
      exact ih (dvd_add hsmall (dvd_refl _)) ht (by rw [e]; exact hhi)
        (Nat.le_of_lt_succ hlt) hl
    next ht =>
      exact ih hsmall hlo (lt_of_not_ge ht) (Nat.le_of_lt_succ hlt) hl

end MWISR.Geo
