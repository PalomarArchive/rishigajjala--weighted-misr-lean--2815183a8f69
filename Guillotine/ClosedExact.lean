module

public import Guillotine.ClosedLabels
public import Guillotine.DP

@[expose] public section

/-!
# Exact optimization on original labels

Run the ordinary endpoint-grid dynamic program once on the distinct
widened rectangles, priced by the heaviest input label in each fiber.
The returned labels form a strict slicing tree on the original closed
coordinates. Its score is optimal among such trees, even for signed
weights.
-/
noncomputable section
namespace Guillotine
open Finset
open scoped Classical
set_option autoImplicit false
open MWISR

variable {s U V T : Family} {R : Rectangles} {w : Values} {i j : ℕ} {d : Bool} {p : ℝ}
variable {A B : Finset Rect} {a b : Rect}

open ClosedGrid

def closedBest : LabelSolver := fun s R w =>
  decode s R w (best (input s R) (price s R w))

theorem closedBestCertified : ClosedDP closedBest := by
  intro s R w
  obtain ⟨h,e,opt⟩ := best_exact (input s R) (price s R w)
  have tree := decode_sep w h e
  refine ⟨tree.packed (decode_sub w h),tree,?_⟩
  intro T sub ht
  rw [closedBest,decode_weight w h]
  exact (image_weight w (ht.packed sub)).trans
    (opt _ (image_sub R sub) (push_sep ht sub))

theorem closedBest_reencode (s : Family) (R : Rectangles) (w : Values) :
    (closedBest s R w).image (embed s R) = best (input s R) (price s R w) :=
  reencode w (best_exact _ _).1

theorem closedBest_ranked (s : Family) (R : Rectangles) (w : Values) :
    Sep ((closedBest s R w).image (embed s R)) := by
  rw [closedBest_reencode]
  exact (best_exact _ _).2.1

/-- With positive area, the geometric image on the actual unmodified
coordinates is guillotine separable as well. -/
theorem closedBest_direct (w : Values) (pos : ∀ i ∈ s, (R i).PositiveArea) :
    Sep ((closedBest s R w).image (directRect R)) := by
  obtain ⟨m,h,_⟩ := closedBestCertified s R w
  have sub := mem_powerset.mp (mem_filter.mp m).1
  exact h.direct fun _ e => pos _ (sub e)

end Guillotine
