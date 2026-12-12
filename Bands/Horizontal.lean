module

public import Bands.Combine

@[expose] public section

/-! Subdividing a band. The same certificate works for a costly middle
box and for the special case of a full-width current fragment. -/
noncomputable section
open Classical Finset CutCount
namespace Bands

/-- Induction hypothesis for all strictly less costly recursive positions. -/
def Smaller (B : Problem) (n : ℕ) : Prop :=
  ∀ (P : Box) (t : ℕ), fuel B t P < n → Site B P → Room B P t → Built B P t

structure Evidence (B : Problem) (P : Box) (F : Finset ℕ) : Prop where
  sub : F ⊆ B.heavy ∪ B.light
  meets : ∀ i ∈ F, Overlap (B.rect i).Y P.Y
  costly : ∀ z ∈ B.ax, P.X.hit z → (∑ i ∈ F, B.w i) <
    B.L * (∑ i ∈ F with (B.rect i).X.hit z, B.w i)

def rows (P : Box) (C : Finset Span) : Finset Box := C.image fun J => ⟨P.X,J⟩

lemma mem_rows {P Q : Box} {C : Finset Span} :
    Q ∈ rows P C ↔ Q.X = P.X ∧ Q.Y ∈ C := by
  constructor
  · intro h
    obtain ⟨J,m,rfl⟩ := mem_image.mp h
    exact ⟨rfl,m⟩
  · rintro ⟨e,m⟩
    exact mem_image.mpr ⟨Q.Y,m,by rw [← e]⟩

variable {B : Problem} {P : Box} {C : Finset Span} {lines : Finset ℝ}
  {F : Finset ℕ} {t n : ℕ}

lemma row_pieces (s : Split B.D B.bands B.rank B.ay P.Y C lines) :
    Pieces P (rows P C) := by
  constructor
  · intro Q hQ
    obtain ⟨e,m⟩ := mem_rows.mp hQ
    exact ⟨e ▸ srefl _, (s.child _ m).2.1⟩
  · intro Q hQ U hU meet
    obtain ⟨e,m⟩ := mem_rows.mp hQ
    obtain ⟨f,o⟩ := mem_rows.mp hU
    have eq := s.separated _ m _ o (yOverlap meet)
    calc
      Q = ⟨Q.X,Q.Y⟩ := rfl
      _ = ⟨U.X,U.Y⟩ := by rw [e,f,eq]
      _ = U := rfl

lemma row_site (site : Site B P) (s : Split B.D B.bands B.rank B.ay P.Y C lines)
    {Q : Box} (hQ : Q ∈ rows P C) : Site B Q := by
  obtain ⟨e,m⟩ := mem_rows.mp hQ
  have h := site.horizontal (s.child _ m).1 (s.child _ m).2.1
  rw [← e] at h
  exact h

def supportAt (B : Problem) (P : Box) (F : Finset ℕ) (lines : Finset ℝ) :
    HSupport := ⟨P,lines,F,B.ax.filter P.X.hit,B.cap⟩

lemma Evidence.valid (ev : Evidence B P F) (v : Valid B) (site : Site B P)
    (s : Split B.D B.bands B.rank B.ay P.Y C lines) :
    Costly B (supportAt B P F lines) := by
  refine ⟨site.fit,site.grid v,rfl,ev.sub,ev.meets,s.line_count,s.internal,rfl,?_⟩
  intro z hz
  obtain ⟨a,h⟩ := mem_filter.mp hz
  exact ev.costly z a h

lemma Evidence.full (v : Valid B) {i : ℕ} (active : Active B P i)
    (full : P.X.within (B.rect i).X) : Evidence B P {i} := by
  constructor
  · exact singleton_subset_iff.mpr (mem_union_left _ active.1)
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    exact yOverlap active.2
  · intro z _ hz
    have hit := shup full hz
    have pos := v.positive i (mem_union_left _ active.1)
    have h := mul_lt_mul_of_pos_right v.Lgt pos
    simpa [sum_filter,hit] using h

/-- Subdividing always uses one support box. The parameter t here is
the number of tests *after* a possible vertical test at the parent.
Only the weaker corner bound at t+1 is needed before the band descends. -/
lemma horizontal (v : Valid B) (ih : Smaller B n) (le : fuel B t P ≤ n)
    (site : Site B P) (room : Room B P (t+1)) (ay : Stab B.ay P.Y)
    (clear : ClearY B P) (yp : 0 < (yt B P).card) (ev : Evidence B P F) :
    Built B P t := by
  obtain ⟨C,lines,s⟩ := v.tree.split _ site.band ay
  have pcs := row_pieces (P := P) s
  have same (Q) (hQ : Q ∈ rows P C) := (mem_rows.mp hQ).1
  have rank (Q) (hQ : Q ∈ rows P C) : B.rank Q.Y < B.rank P.Y :=
    (s.child _ (mem_rows.mp hQ).2).2.2
  have count : (rows P C).card ≤ B.D := card_image_le.trans s.count
  have plans (Q) (hQ : Q ∈ rows P C) :
      Makes B Q t (B.rank P.Y - 1) (charge B t Q) := by
    have sub := pcs.sub _ hQ
    have lt := rank Q hQ
    have smaller := (fuel_hor sub lt t).trans_le le
    have plan := ih Q t smaller (row_site site s hQ) (room.descend sub lt)
    exact plan.weaken le_rfl (by omega) le_rfl
  have base := combine pcs (charge B t) plans
  have route (i) (hi : i ∈ live B P) :
      (supportAt B P F lines).marks (B.rect i) ∨ delegated B (rows P C) i := by
    obtain ⟨a,b⟩ := mem_live.mp hi
    rcases s.cover _ b.2 with cut | ⟨J,hJ,sub⟩
    · exact .inl ⟨b,cut⟩
    · exact .inr ⟨⟨P.X,J⟩,mem_rows.mpr ⟨rfl,hJ⟩,mem_live.mpr ⟨a,b.1,sub⟩⟩
  have result := base.cut (goal' := fun i => i ∈ live B P) _ (ev.valid v site s)
    (brefl P) route
  have rp := site.rank_pos v
  exact result.weaken le_rfl (by omega) (charge_horizontal pcs same count clear yp rp rank t)

end Bands
