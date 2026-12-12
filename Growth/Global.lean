module

public import Growth.Entries
public import Upper.Frame
public import Upper.Scans

@[expose] public section

open Classical Finset
noncomputable section
namespace Growth

open GridMW CutCount

/-! Charge the global tables for the two orientations and all deleted
residue classes. Every small-box entry uses its stored previous table.
No two occurrences of the same short input are identified. -/

def boxLimit (n : ℕ) := (2+2*n+n^2)^4

def boxCharge (A : Board) (B : Trial) (j : ℕ) (Q : Box) :=
  1 + (A.splits Q).card +
    if Small A B j Q then
      coarseChecks A B j Q + localCharge (cachedTask A B MWISR.method j Q)
    else 0

def passCharge (A : Board) (B : Trial) :=
  ∑ j ∈ range A.scale.D, ∑ Q ∈ A.boxes, boxCharge A B (j+1) Q

def both (A : Board) :=
  ∑ r ∈ range A.scale.T, (passCharge A (A.trial r) + passCharge A.turn (A.trial r))

def entryLimit (a : Scale) (n : ℕ) :=
  1 + (1 + boxLimit n)^4 + (coarseLimit a.k (n^2) + localBound a (n+boxLimit n))

def fullLimit (a : Scale) (n : ℕ) :=
  let p := a.D * (boxLimit n * entryLimit a n)
  a.T * (p+p)

structure Limited (A : Board) (n : ℕ) : Prop where
  size : A.labels.card ≤ n
  frame : Framed A
  boxes : A.boxes.card ≤ boxLimit n
  atoms : A.cloud.atoms.card ≤ n^2

variable {A : Board} {B : Trial} {j n : ℕ} {Q : Box}

lemma box_cap (h : A.Valid) (b : B.Valid A) (v : Limited A n)
    (u : 0 < j) (l : j ≤ A.scale.D) (g : A.grid Q) :
    boxCharge A B j Q ≤ entryLimit A.scale n := by
  unfold boxCharge entryLimit
  refine Nat.add_le_add (Nat.add_le_add_left ((split_count_sharp A Q).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left v.boxes _) _)) _) ?_
  split
  next sm =>
    have t := cached_valid h b MWISR.method_correct v.frame u l g sm
    exact Nat.add_le_add (coarse_checks h b sm v.atoms) (local_bound
      ((candidate_count _).trans (Nat.add_le_add v.size v.boxes)) t)
  next => exact Nat.zero_le _

lemma pass_cap (h : A.Valid) (b : B.Valid A) (v : Limited A n) :
    passCharge A B ≤ A.scale.D * (boxLimit n * entryLimit A.scale n) := by
  refine count (card_range _).le ?_
  intro k m
  exact count v.boxes (fun _ y =>
    box_cap h b v (Nat.succ_pos _) (mem_range.mp m) (is_box.mp y))

theorem both_cap (h : A.Valid) (v : Limited A n) (w : Limited A.turn n) :
    both A ≤ fullLimit A.scale n := by
  refine count (card_range _).le ?_
  intro r m
  have b := h.validTrial (mem_range.mp m)
  exact Nat.add_le_add (pass_cap h b v) (pass_cap h.transpose b.transpose w)

lemma limited (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values) (π : Atom → ℝ)
    (a : Scale) : Limited (build s R w π a) s.card ∧ Limited (build s R w π a).turn s.card :=
  ⟨⟨le_rfl,build_framed _ _ _ _ _,build_boxes _ _ _ _ _,rows_card _ _⟩,
   ⟨le_rfl,(build_framed _ _ _ _ _).turn,build_turn_boxes _ _ _ _ _,rows_card _ _⟩⟩

variable {ι : Type*} {b f g h : ι → ℕ}

lemma boxes_poly (b : ι → ℕ) : Poly b (fun i => boxLimit (b i)) :=
  (((const _ 2).add ((const _ 2).mul (refl b))).add ((refl b).pow 2)).pow 4

lemma scans_poly (pf : Poly b f) (k : ℕ) :
    Poly b (fun i => coarseLimit k (f i)) := by
  have u := pf.add (const _ 2)
  have v := ((const _ k).add (u.pow 3)).add
    (((u.add (const _ 2)).pow 2).mul (u.add (const _ 1)))
  exact ((pf.pow 3).add (pf.pow 3)).add
    ((((const _ 2).mul u).add (const _ 1)).mul v)

lemma entry_poly (b : ι → ℕ) (α : ℝ) :
    Poly b (fun i => entryLimit (parameters α (b i)) (b i)) := by
  have u := boxes_poly b
  have x := local_poly ((refl _).add u) α
  have y := scans_poly ((refl b).pow 2) (32*(trials α+3)+1)
  exact ((const _ 1).add (((const _ 1).add u).pow 4)).add (y.add x)

theorem full_poly (b : ι → ℕ) (α : ℝ) :
    Poly b (fun i => fullLimit (parameters α (b i)) (b i)) := by
  have size := (len_poly b).comp (degree_D b α)
  have p := size.mul ((boxes_poly b).mul (entry_poly b α))
  exact (const _ (trials α)).mul (p.add p)

end Growth
