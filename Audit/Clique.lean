module

public import Audit.Encode
public import OpenInput.Solution

@[expose] public section

/-! Compare a graph LP with capacity at every real point. Work with
an actual maximum, not a conditional statement about an assumed optimum. -/
noncomputable section
namespace Article
open Finset Convention
open scoped Classical
set_option autoImplicit false

variable {F : Family} {c : Convention} {A : Labels} {i j : ℕ} {w x : Weights F}

theorem clique_iff (v : Valid c F) :
    Clique c F A ↔ A ⊆ F.ids ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (encode c F i).Meets (encode c F j) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i a j b ne
    by_contra q
    exact h.2 i a j b ne ((apart_iff v (h.1 a) (h.1 b)).mp q)
  · exact fun h => ⟨h.1,fun i a j b ne g =>
      (apart_iff v (h.1 a) (h.1 b)).mpr g (h.2 i a j b ne)⟩

/-- A clique contains a common point at a pair of starts in the closed
encoding. In the interior convention the starts are those of the shrunk boxes. -/
theorem helly (v : Valid c F) (q : Clique c F A) (ne : A.Nonempty) :
    ∃ p : MWISR.Point, ∀ i ∈ A, (encode c F i).Hit p := by
  let R := encode c F
  have common (i : ℕ) (a : i ∈ A) (j : ℕ) (b : j ∈ A) : (R i).Meets (R j) := by
    by_cases e : i = j
    · subst j
      exact ⟨_,MWISR.PackingLP.corner _,MWISR.PackingLP.corner _⟩
    exact ((clique_iff v).mp q).2 i a j b e
  obtain ⟨i,mi,xi⟩ := exists_max_image A (fun k => (R k).X.lo) ne
  obtain ⟨j,mj,yj⟩ := exists_max_image A (fun k => (R k).Y.lo) ne
  refine ⟨((R i).X.lo,(R j).Y.lo),?_⟩
  intro k mk
  obtain ⟨_,u,z⟩ := common i mi k mk
  obtain ⟨_,a,b⟩ := common j mj k mk
  exact ⟨⟨xi k mk,u.1.1.trans z.1.2⟩,yj k mk,a.2.1.trans b.2.2⟩

theorem feasible_iff (v : Valid c F) (x : Weights F) :
    Feasible c F x ↔ MWISR.Feas F.ids (encode c F) (extend x) := by
  constructor
  · intro h
    refine ⟨weights_nonneg h.1,fun p => h.2 _ ((clique_iff v).mpr ?_)⟩
    exact ⟨filter_subset _ _,fun _ a _ b _ => ⟨p,(mem_filter.mp a).2,(mem_filter.mp b).2⟩⟩
  · intro h
    constructor
    · intro i hi
      simpa only [extend,dite_eq_left hi] using h.1 _ hi
    intro U q
    rcases U.eq_empty_or_nonempty with e|ne
    · simp [weight,e]
    obtain ⟨p,hp⟩ := helly v q ne
    refine le_trans ?_ (h.2 p)
    exact sum_le_sum_of_subset_of_nonneg
      (fun i m => mem_filter.mpr ⟨q.1 m,hp i m⟩)
      (fun i m _ => h.1 i (mem_filter.mp m).1)

/-- Literal equivalence with (1) on the original, unranked coordinates. -/
theorem original_lp (v : Valid c F) (x : Weights F) :
    Feasible c F x ↔
      match c with
      | .closed => MWISR.Feas F.ids (raw F) (extend x)
      | .interior => MWISR.InteriorFeas F.ids (raw F) (extend x) := by
  rw [feasible_iff v]
  cases c with
  | closed => rfl
  | interior => exact MWISR.OpenInput.shrunk_feas (proper v) _

theorem attain_lp (v : Valid c F) (w : Weights F) :
    ∃ x : Weights F, Feasible c F x ∧
      ∀ y : Weights F, Feasible c F y → objective w y ≤ objective w x := by
  obtain ⟨z,m⟩ := MWISR.PackingLP.exists_optimal F.ids (encode c F) (extend w)
  let x : Weights F := fun i _ => z i
  have xz (i : ℕ) (hi : i ∈ F.ids) : extend x i = z i := by
    simp only [extend,dite_eq_left hi,x]
  refine ⟨x,(feasible_iff v x).mpr ⟨fun i hi => (xz i hi).symm ▸ m.1.1 i hi,?_⟩,?_⟩
  · intro p
    apply le_trans (le_of_eq _) (m.1.2 p)
    exact sum_congr rfl fun i hi => xz i (mem_filter.mp hi).1
  · intro y fy
    refine (m.2 (extend y) ((feasible_iff v y).mp fy)).trans_eq ?_
    exact sum_congr rfl fun i hi => congrArg (extend w i * ·) (xz i hi).symm

def rounded : Solver
  | .closed,F,w => MWISR.rankedLPAlgorithm F.ids (raw F) (extend w)
  | .interior,F,w => MWISR.interiorLPAlgorithm F.ids (raw F) (extend w)

theorem rounding (v : Valid c F) (hw : Nonnegative w) :
    Packing c F (rounded c F w) ∧
    ∀ x : Weights F, Feasible c F x →
      objective w x ≤ 262144 * weight w (rounded c F w) := by
  cases c with
  | closed =>
    obtain ⟨a,b⟩ := MWISR.rankedLPCertified F.ids (raw F) (extend w) (weights_nonneg hw)
    exact ⟨(packed_iff v).mp a,fun x fx => b _ ((original_lp v x).mp fx)⟩
  | interior =>
    obtain ⟨a,b⟩ := MWISR.interiorLPCertified F.ids (raw F) (extend w) (proper v) (weights_nonneg hw)
    have h := (packed_iff (U := rounded .interior F w) v)
    rw [encode,MWISR.OpenInput.shrunk_packings (proper v)] at h
    exact ⟨h.mp a,fun x fx => b _ ((original_lp v x).mp fx)⟩

theorem theorem3 : Theorem3 rounded := by
  intro c F v w hw
  obtain ⟨x,f,m⟩ := attain_lp v w
  obtain ⟨p,b⟩ := rounding v hw
  have t : objective w x ≤ (2:ℝ)^18 * weight w (rounded c F w) := by
    norm_num
    exact b x f
  exact ⟨p,x,f,m,t.trans (mul_le_mul_of_nonneg_left (le_opt p w) (by norm_num)),
    (div_le_iff₀ (by norm_num : 0 < (2:ℝ)^18)).mpr (by rw [mul_comm]; exact t)⟩

theorem corollary33 : FractionalColoring := by
  intro c F v ω k
  obtain ⟨z,nn,m,cover⟩ := MWISR.solveFractionalColoring F.ids (encode c F) ω
    (fun A a b => k A ((clique_iff v).mpr ⟨a,b⟩))
  rw [same_sets v]
  exact ⟨z,nn,by norm_num; exact m,cover⟩

end Article
