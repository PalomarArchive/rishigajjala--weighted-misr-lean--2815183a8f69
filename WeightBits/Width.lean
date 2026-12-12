module

public import WeightBits.Points
public import Growth.Parameters

@[expose] public section

/-!
# A uniform polynomial bit budget

The largest exponent needed for a group denominator is at most (D+1)T.
We allow the bucket search, the trial shift, and the profit ceiling in the
same range. The estimates use m ≤ 2^m for natural numbers. They are chosen
for a uniform polynomial bound, not for a sharp bit count.
-/
open Classical Finset MWISR.LPShare
noncomputable section
namespace GridMW.WeightBits

def powers (a : Scale) := (a.D+1)*a.T + a.T + 2 + a.D

def source (n b p : ℕ) := n + b + p + visitBits n

def chunk (a : Scale) (q n b p : ℕ) :=
  source n b p + q + (a.D*32)*powers a + a.g + Layer.capacity a.g

def width (a : Scale) (q n b p : ℕ) := 10*chunk a q n b p + 1

section Growth
open Growth

theorem width_poly {ι : Type*} (q : ℕ) (n b p : ι → ℕ) :
    Poly (fun i => n i + b i + p i)
      (fun i => width (parameters (1/(q:ℝ)) (n i)) q (n i) (b i) (p i)) := by
  let α := 1/(q:ℝ)
  let N := fun i => n i + b i + p i
  have sz : Poly N n := (Growth.refl N).mono (fun i => by unfold N; omega)
  have d := sz.comp ((len_poly n).comp (degree_D n α))
  have g := sz.comp ((len_poly n).comp (anchors n α))
  have exp := ((((d.add (const _ 1)).mul (const _ (trials α))).add
    (const _ (trials α))).add (const _ 2)).add d
  have v := ((const _ 12).mul (sz.pow 3)).add (sz.pow 2)
  have base := (((((Growth.refl N).add v).add (const _ q)).add
    ((d.mul (const _ 32)).mul exp)).add g).add (Growth.capacity g)
  exact ((const _ 10).mul base).add (const _ 1)

theorem polynomial (q : ℕ) : ∃ k : ℕ, ∀ n b p : ℕ,
    width (parameters (1/(q:ℝ)) n) q n b p ≤ (n+b+p+2)^k := by
  obtain ⟨k,hk⟩ := width_poly (ι := ℕ × ℕ × ℕ) q Prod.fst
    (fun i => i.2.1) (fun i => i.2.2)
  exact ⟨k,fun n b p => hk (n,b,p)⟩

end Growth

lemma maxProfit_int (a : Scale) (q : ℕ) (acc : a.α = 1/(q:ℝ)) :
    Growth.maxProfit a = Layer.capacity a.g * (a.D^32)^(a.T+1) * q := by
  let v := Layer.capacity a.g * (a.D^32)^(a.T+1) * q
  have e : (Layer.capacity a.g : ℝ) * a.Γ^(a.T+1) / a.α = (v : ℝ) := by
    unfold v Scale.Γ Scale.L
    rw [acc,div_div_eq_mul_div,div_one,← pow_mul (a.D : ℝ) 4 8]
    push_cast
    rfl
  rw [Growth.maxProfit,e,Nat.ceil_natCast]

/-- Common bounds once for a board, before the group and trial are chosen. -/
structure Encoded (A : Board) (d : ℕ) : Prop where
  n : Fits d A.labels.card
  best : Fits d A.best
  weights : ∀ i ∈ A.labels, Fits d (A.w i)
  sums : ∀ I ⊆ A.labels, Fits d (A.W I)
  prices : Prices A.cloud d
  tolerance : Fits d A.scale.α
  powers : ∀ k ≤ WeightBits.powers A.scale, Fits d (A.scale.Γ^k)
  grid : A.scale.g ≤ 2^d
  capacity : Fits d (Layer.capacity A.scale.g)

variable {A : Board} {q d p : ℕ}

theorem encoded (E : Encoding A.labels A.w) (ne : A.labels.Nonempty)
    (pq : 0 < q) (acc : A.scale.α = 1/(q:ℝ))
    (pc : Prices A.cloud (source A.labels.card E.bits p)) :
    Encoded A (chunk A.scale q A.labels.card E.bits p) := by
  let d := chunk A.scale q A.labels.card E.bits p
  have all : source A.labels.card E.bits p ≤ d := by unfold d chunk; omega
  have sums : A.labels.card+E.bits ≤ d := by unfold source at all; omega
  have gamma : Fits (A.scale.D*32) A.scale.Γ := by
    unfold Scale.Γ Scale.L
    rw [← pow_mul]
    exact (Fits.small (le_refl A.scale.D)).pow 32
  refine ⟨Fits.small (by omega : A.labels.card ≤ d),
    (best_fits E ne).mono (by omega : E.bits ≤ d),
    fun _ m => (weight_fits E m).mono (by omega : E.bits ≤ d),
    fun _ m => (subset_fits E m).mono sums,fun _ m => (pc _ m).mono all,?_,?_,?_,?_⟩
  · rw [acc,one_div]
    exact (Fits.small (by unfold d chunk; omega : q ≤ d)).inv (cast_pos pq)
  · intro k hk
    exact (gamma.pow k).mono ((Nat.mul_le_mul_left _ hk).trans
      (by unfold chunk; omega))
  · exact (by unfold chunk; omega : A.scale.g ≤ chunk A.scale q A.labels.card E.bits p).trans
      Nat.lt_two_pow_self.le
  · exact Fits.small (by unfold chunk; omega)

lemma encoded_counts (E : Encoding A.labels A.w) (h : A.Valid) (ne : A.labels.Nonempty)
    (pq : 0 < q) (acc : A.scale.α = 1/(q:ℝ)) (c : Counts A) :
    Encoded A (chunk A.scale q A.labels.card E.bits 0) :=
  encoded E ne pq acc (fun _ m => (Counts.prices E h ne c _ m).mono
    (by unfold source; omega))

lemma encoded_binary (E : Encoding A.labels A.w) (ne : A.labels.Nonempty)
    (pq : 0 < q) (acc : A.scale.α = 1/(q:ℝ)) (c : BinaryPrices A.cloud) :
    Encoded A (chunk A.scale q A.labels.card E.bits (A.cloud.atoms.card+c.bits)) :=
  encoded E ne pq acc (fun _ m => (c.prices _ m).mono (by unfold source; omega))

end GridMW.WeightBits
