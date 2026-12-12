module

public import Upper.Build
public import Upper.Cache

@[expose] public section

/-!
# Validity of every cached small-box instance

We can fill the entire public grid. All of its coordinates lie in the
closed frame, including the coordinates of all dual row markers.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW

def Framed (A : Board) : Prop := ∀ P, A.grid P → P.within A.outer

lemma Framed.turn {A : Board} (h : Framed A) : Framed A.turn := by
  intro P p
  have m := h P.turn ⟨p.2,p.1⟩
  exact ⟨m.2,m.1⟩

lemma mark_in_frame (X : Finset ℝ) (r : ℝ) : (frame X).hit (marker X r) := by
  have h : ((X.filter (· < r)).card : ℝ) ≤ X.card := by exact_mod_cast card_filter_le _ _
  have k : 0 ≤ ((X.filter (· < r)).card : ℝ) := by positivity
  simp only [Span.hit,frame,marker]
  constructor <;> linarith

lemma lines_in_frame {s : IDSet} {H : Span} {f : ℕ → Span} {V : Finset Atom}
    {z : Atom → ℝ} {I : Span}
    (ends : Ends (linesOn s H f V z) I)
    (o : ∀ i, (f i).within H) (p : ∀ u, H.hit (z u)) : I.within H := by
  have inside (x) (m : x ∈ linesOn s H f V z) : H.lo ≤ x ∧ x ≤ H.hi := by
    rcases mem_insert.mp m with rfl|h
    · exact ⟨le_rfl,H.proper.le⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨H.proper.le,le_rfl⟩
    rcases mem_union.mp h with k|k
    · rcases mem_union.mp k with l|l <;> obtain ⟨i,_,rfl⟩ := mem_image.mp l
      · exact ⟨(o i).1,(f i).proper.le.trans (o i).2⟩
      · exact ⟨(o i).1.trans (f i).proper.le,(o i).2⟩
    · obtain ⟨u,_,rfl⟩ := mem_image.mp k
      exact ⟨(p u).1.le,(p u).2.le⟩
  exact ⟨(inside _ ends.1).1,(inside _ ends.2).2⟩

theorem build_framed (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) (a : Scale) : Framed (build s R w π a) :=
  fun _ p => ⟨lines_in_frame p.1 (fun _ => opened_fit _ _) (fun _ => mark_in_frame _ _),
    lines_in_frame p.2 (fun _ => opened_fit _ _) (fun _ => mark_in_frame _ _)⟩

theorem build_within (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) (a : Scale) {Q : Box} (m : (build s R w π a).grid Q) :
    Q.within (build s R w π a).outer :=
  build_framed s R w π a Q m

theorem turn_within (s : IDSet) (R : MWISR.Rectangles) (w : MWISR.Values)
    (π : Atom → ℝ) (a : Scale) {Q : Box} (m : (build s R w π a).turn.grid Q) :
    Q.within (build s R w π a).turn.outer :=
  (build_framed s R w π a).turn Q m

variable {A : Board} {B : Trial} {j : ℕ} {Q : Box} {l : LocalMethod}

theorem cached_stored (h : A.Valid) (b : B.Valid A) (hf : LocalTheorem l)
    (hj : j ≤ A.scale.D) :
    Stored A B j (readCache (cached A B (innerMenu l) j).1) := by
  intro P p sub
  rw [cached_inner A B l j p]
  exact matrix_valid h b (menu_correct _ hf) hj _ p sub

def cachedTask (A : Board) (B : Trial) (l : LocalMethod) (j : ℕ) (Q : Box) : Inner.Task :=
  ⟨A,B,j,Q,readCache (cached A B (innerMenu l) (j-1)).1,coarseGrid A B j Q⟩

theorem cached_valid (h : A.Valid) (b : B.Valid A) (hf : LocalTheorem l)
    (frame : Framed A) (pj : 0 < j) (hj : j ≤ A.scale.D)
    (g : A.grid Q) (sm : Small A B j Q) :
    (cachedTask A B l j Q).Valid :=
  ⟨h,b,pj,frame Q g,sm,cached_stored h b hf ((Nat.sub_le _ _).trans hj),coarseValid h b g sm⟩

end GridMW
