module

public import Layer.Solution

@[expose] public section

/-! Explicit bounds on finite enumerations and on all calls to the
supplied short-list routine. -/
open Classical Finset PackingGrid Faces
noncomputable section
namespace Layer
set_option autoImplicit false
variable {D : Plane} {U I X Y : IDs} {w : Profits} {g J t b h i : ℕ} {θ : ℝ} {f : Solver}
variable {s c : State} {E G : Set Cell} {F : Forest} {B C : Bag}
variable {A : Instance} {prev : Cache} {q : Bool} {x y : ℕ}


def answerBound (g J : ℕ) := (capacity g * J + 1)^2

def menuBound (n g J t : ℕ) := stateBound n t * answerBound g J + 1

def recordBound (n g J t : ℕ) :=
  n^(bagBound t) * (n*4+1) * (menuBound n g J t)^((bagBound t+1)^2)

def callBound (n g J t : ℕ) := stateBound n t * menuBound n g J t

theorem bounded_choices (a : A.OK) (sol : A.Solves θ f) (k : ℕ)
    (p : State → Prop) [DecidablePred p] :
    (insert ∅ ((A.states.filter p).biUnion (A.entries f k))).card ≤
      menuBound A.input.card A.g A.J A.t := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_cover (fun s _ => entries_card a sol k s)).trans
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (states_card _))

theorem designations_card (a : A.OK) (sol : A.Solves θ f) (k : ℕ) (s : State) :
    (A.designations (A.entries f k) s).card ≤ menuBound A.input.card A.g A.J A.t :=
  (card_filter_le _ _).trans (bounded_choices a sol k _)

theorem menu_card (a : A.OK) (sol : A.Solves θ f) (k : ℕ) (s : State)
    (T : IDs) (E : Set Cell) :
    (A.menu (A.entries f k) s T E).card ≤ menuBound A.input.card A.g A.J A.t :=
  bounded_choices a sol k (fun c => c.outside = T ∧ c.region = E ∧ c.region ⊂ s.region)

theorem combinations_card {α : Type*} (S : Finset α) (L : α → Finset IDs) {m : ℕ}
    (h : ∀ x, (L x).card ≤ m) : (combinations S L).card ≤ m^S.card := by
  apply card_image_le.trans
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : ↥S, m := prod_le_prod (fun x _ => h x.val)
    _ = _ := by simp

theorem records_card (a : A.OK) (sol : A.Solves θ f) (k : ℕ) (s : State) (X : IDs) :
    (A.records (A.entries f k) s X).card ≤ recordBound A.input.card A.g A.J A.t := by
  let b := A.width
  let C := names A.input b ×ˢ options (A.input ×ˢ (univ : Finset Direction))
  let m := menuBound A.input.card A.g A.J A.t
  have pos : 0 < m := Nat.succ_pos _
  have c : C.card ≤ A.input.card^b * (A.input.card*4+1) := by
    dsimp only [C]
    rw [card_product,names_card]
    apply Nat.mul_le_mul_left
    apply (options_card _).trans
    simp [card_product,Direction,Fintype.card_prod]
  apply (card_filter_le _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right (m^((b+1)^2)) c)
  apply card_cover
  intro p hp
  apply card_image_le.trans
  apply (combinations_card _ _ (menu_card a sol k s _)).trans
  have cap : (core p.1 ∪ port p.2).card ≤ b+1 :=
    (card_union_le _ _).trans (Nat.add_le_add (core_card _) (port_card _))
  exact Nat.pow_le_pow_right pos ((chambers_card _ _).trans (Nat.pow_le_pow_left cap 2))

/-- Exactly the lists offered during the finite pass for oracle f. -/
def Instance.requests (A : Instance) (f : Solver) : Finset IDs :=
  A.states.biUnion fun s =>
    let prev := A.entries f (A.level s)
    (A.designations prev s).image (A.short prev s)

theorem requests_card (a : A.OK) (sol : A.Solves θ f) :
    (A.requests f).card ≤ callBound A.input.card A.g A.J A.t := by
  apply le_trans _ (Nat.mul_le_mul_right _ (states_card A))
  apply card_cover
  exact fun s _ => card_image_le.trans (designations_card a sol _ s)

theorem requests_small (a : A.OK) (h : I ∈ A.requests f) :
    I ⊆ A.input ∧ I.card ≤ listBound A.g A.J A.t := by
  obtain ⟨s,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨X,_,rfl⟩ := mem_image.mp hi
  exact ⟨(short_sub a _ _ _).trans (available_sub ..),short_size a _ _ _⟩

/-- The calls are adaptive. Agreement on the lists actually offered
during one run suffices to reproduce the entire table of that run. -/
theorem request_congr {f' : Solver} (h : ∀ I ∈ A.requests f, f I = f' I) (n : ℕ) :
    A.entries f n = A.entries f' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Instance.entries,Instance.entries,← ih]
    funext s
    split_ifs with hs
    · obtain ⟨m,e⟩ := hs
      subst n
      unfold Instance.update
      congr 2
      apply biUnion_congr rfl
      intro X hx
      have call := h _ (mem_biUnion.mpr ⟨s,m,mem_image_of_mem _ hx⟩)
      unfold Instance.offer
      dsimp only
      rw [call]
    · rfl

end Layer
