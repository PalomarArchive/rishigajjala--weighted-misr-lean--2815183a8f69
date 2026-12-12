module

public import MWISR.Base

@[expose] public section

/-!
Signs are Booleans. The positive sign is true and its geometric direction
is vertical. All scales W are actual values 4^k, including W=1.
-/
noncomputable section
open Classical Finset
namespace MWISR

abbrev Shares := ℕ → ℕ → Bool → ℝ

variable {s : Family} {R : Rectangles} {m : Mass} {L : ℕ}

def Box.axis (S : Box) (d : Bool) : Seg := if d then S.Y else S.X

def Box.Arrow (S T : Box) (d : Bool) : Prop :=
  (S.axis d).Spans (T.axis d) ∧ (S.axis (!d)).EndIn (T.axis (!d))

def Box.Cross (S T : Box) (d : Bool) : Prop :=
  (S.axis d).Spans (T.axis d) ∧ (T.axis (!d)).Spans (S.axis (!d))

def GeoCert.pos (G : GeoCert s R m L) (e : Bool) (i : ℕ) : ℕ :=
  if e then G.label i else 4^L - 1 - G.label i

def GeoCert.allowed (G : GeoCert s R m L) (W : ℕ) (d : Bool) (i j : ℕ) : Prop :=
  (R i).Arrow (R j) d ∧ (d = true → G.removal i = W → ¬(R j).Y.Hit (G.mark i))

def GeoCert.wide (G : GeoCert s R m L) (W : ℕ) (d : Bool) (i j : ℕ) (e : Bool) : Prop :=
  G.allowed W d i j ∧ G.pos e i < G.pos e j ∧ G.pos e j < G.pos e i + W

def GeoCert.narrow (G : GeoCert s R m L) (W : ℕ) (d : Bool) (i j : ℕ) (e : Bool) : Prop :=
  G.allowed W d i j ∧ 4*G.pos e i + W < 4*G.pos e j ∧ 4*G.pos e j < 4*G.pos e i + 3*W

def GeoCert.load (G : GeoCert s R m L) (a : Shares) (W : ℕ) (d : Bool) (j : ℕ) : ℝ :=
  ∑ i ∈ s, ∑ e : Bool, if G.wide W d i j e then a W i e else 0

def GeoCert.bill (G : GeoCert s R m L) (a : Shares) (W : ℕ) (d : Bool) (j : ℕ) : ℝ :=
  ∑ i ∈ s, ∑ e : Bool, if G.narrow W d i j e then a W i e else 0

def below (L : ℕ) (a : Shares) (W j : ℕ) : ℝ :=
  ∑ w ∈ scales L with w < W, ∑ e : Bool, a w j e

structure SharesOK (G : GeoCert s R m L) (a : Shares) : Prop where
  nonneg : ∀ W ∈ scales L, ∀ i ∈ s, ∀ e, 0 ≤ a W i e
  vanish : ∀ W ∈ scales L, ∀ i ∈ s, W < G.removal i → ∀ e, a W i e = 0
  total : ∀ i ∈ s, (∑ W ∈ scales L, ∑ e : Bool, a W i e) = (m i : ℝ)
  bound : ∀ W ∈ scales L, ∀ d, ∀ j ∈ s, G.removal j ≤ W → G.load a W d j ≤ 512 * (W : ℝ)
  pay : ∀ j ∈ s, (∑ W ∈ scales L, (below L a W j) * (∑ d : Bool, G.bill a W d j) / (W : ℝ))
                              ≤ 1024 * (m j : ℝ)

end MWISR
