module

public import CoarseGrid.Anchors
public import CoarseGrid.Tree

@[expose] public section

/-!
# Explicit local grids for a small box

The construction uses the given dual atoms alone. It never accesses a
comparison packing. The same weighted greedy selection rule, applied with
unit weights on the chosen ordinates, supplies all levels of the hierarchy.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

open CoarseBuild

def bandAxis (A : Board) (B : Trial) (j : ℕ) (Q : Box) : Axis :=
  ⟨ygrid A B j Q,A.scale.D,A.scale.k⟩

def coarseGrid (A : Board) (B : Trial) (j : ℕ) (Q : Box) : Coarse :=
  let a := bandAxis A B j Q
  ⟨xgrid A B j Q,a.G,a.tree a.k Q.Y,a.rank⟩

variable {A : Board} {B : Trial} {j : ℕ} {Q : Box}

theorem coarseValid (h : A.Valid) (b : B.Valid A) (g : A.grid Q) (sm : Small A B j Q) :
    Coarse.Valid A B j Q (coarseGrid A B j Q) := by
  let a := bandAxis A B j Q
  have fits : a.Fits :=
    ⟨(by decide : 2 ≤ 262144).trans h.scales.large,Nat.succ_pos _,
      lt_of_le_of_lt (size h b sm Q.Y A.cloud.y) (capacity h)⟩
  have ends : Ends a.G Q.Y := walls A B j Q Q.Y A.cloud.y
  have branch := Axis.branch fits ends (fits.tall Q.Y)
  exact ⟨on_axis h b g.1 (fun u m => (h.coords u m).1),
    on_axis h b g.2 (fun u m => (h.coords u m).2),
    walls A B j Q Q.X A.cloud.x,size h b sm Q.X A.cloud.x,size h b sm Q.Y A.cloud.y,
    fun I _ => fits.tall I,fun _ v _ w => branch.nested v w,
    branch.hierarchy fits h.scales.branch,fun _ => gapX h b,fun _ => gapY h b⟩

theorem coarseExists (h : A.Valid) (b : B.Valid A) (g : A.grid Q) (sm : Small A B j Q) :
    ∃ Z, Coarse.Valid A B j Q Z :=
  ⟨coarseGrid A B j Q,coarseValid h b g sm⟩

end GridMW
