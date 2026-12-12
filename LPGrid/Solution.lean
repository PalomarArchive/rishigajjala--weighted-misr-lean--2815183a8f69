module

public import LPGrid.Crossings
public import LPGrid.Bounds

@[expose] public section

/-!
# Finite geometric certificate for LP rounding

The only maximizers used by the construction are over explicit finite
sets. The table of labels is built once before the scale tests. The
comparison of a finite maximum with all real positions is a proof only.
-/
noncomputable section
open Classical Finset
namespace MWISR.LPGrid
open Geo

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}

def assemble (A : Labels s R m L) (T : MarkTable) (t : Complete A T) :
    GeoCert s R m L where
  label := A.label
  removal := removal R T
  mark := mark R T
  label_lt := fun _ hi => A.label_lt hi
  removal_mem := by
    intro i hi
    have e : removal R T i = A.rem i := (t i hi).1
    exact e.symm ▸ A.rem_mem i
  mark_hit := fun i hi => (t i hi).2.2.1.2
  inc := fun _ hi _ hj => A.inc hi hj
  depth := fun _ hW => t.depth hW
  base := fun _ hW _ hj _ => t.base hW hj

def cert (s : Family) (R : Rectangles) (m : Mass) (L : ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hd : DepthAtMost s R m (4^L)) : GeoCert s R m L :=
  let A := labels s R m L hm hd
  let T := tabulate A
  assemble A T (fun _ hi => table_spec A hi)

theorem mark_grid (hm : ∀ i ∈ s, 0 < m i) (hd : DepthAtMost s R m (4^L))
    {i : ℕ} (hi : i ∈ s) :
    (cert s R m L hm hd).mark i ∈ starts s (fun j => (R j).Y) :=
  (mem_product.mp (table_spec (labels s R m L hm hd) hi).2.1).2

end MWISR.LPGrid
