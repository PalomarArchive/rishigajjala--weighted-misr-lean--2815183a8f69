module

public import Net.Placement
public import Net.Bags
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The 128 entries in a layer

An occurrence in a unit-square bag is coded by one of its four corners,
the cluster level along that corner's root path, and one of four occupied
quadrants. At most eight cluster levels contribute to one rectangle layer.
-/
open Classical Finset
noncomputable section
namespace Net.Grid

abbrev Bits := Bool × Bool
def choices : Finset Bits := ({false,true} : Finset Bool) ×ˢ ({false,true} : Finset Bool)

theorem in_choices (b : Bits) : b ∈ choices := by
  rcases b with ⟨_ | _,_ | _⟩ <;> simp [choices]

theorem count_choices : choices.card = 4 := by simp [choices]

def corner (f : Point) (u : Bits) : Point :=
  (if u.1 then f.1+1 else f.1,if u.2 then f.2+1 else f.2)

variable {n : ℕ} {f p : Point} {S : Finset ℕ} {i h : ℕ}

private theorem of_cell {x y : ℤ} (he : f = cell n x y) (hn : f ≠ outside) : f = (x,y) := by
  unfold cell at he
  split at he
  · exact he
  exact (hn he).elim

theorem choose_corner (h : Incident n p f) (hn : f ≠ outside) :
    ∃ b : Bits, corner f b = p := by
  rcases h with e | e | e | e
  · exact ⟨(false,false),by rw [of_cell e hn]; simp [corner]⟩
  · exact ⟨(true,false),by rw [of_cell e hn]; simp [corner]⟩
  · exact ⟨(true,true),by rw [of_cell e hn]; simp [corner]⟩
  exact ⟨(false,true),by rw [of_cell e hn]; simp [corner]⟩

private theorem count_witnesses {α : Type*} (T : Finset α) (K : Finset ℕ)
    (W : ℕ → α → Prop)
    (cover : ∀ i ∈ K, ∃ v ∈ T, W i v)
    (unique : ∀ i ∈ K, ∀ j ∈ K, ∀ v, W i v → W j v → i = j) :
    K.card ≤ T.card := by
  by_cases h : Nonempty α
  · let f (i : ℕ) := if hi : i ∈ K then (cover i hi).choose else Classical.arbitrary α
    have hf : ∀ i ∈ K, f i ∈ T ∧ W i (f i) := by
      intro i hi
      dsimp only [f]
      rw [dite_eq_left hi]
      exact (cover i hi).choose_spec
    apply card_le_card_of_injOn f (fun i hi => (hf i hi).1)
    intro i hi j hj he
    exact unique i hi j hj _ (hf i hi).2 (he.symm ▸ (hf j hj).2)
  have hk : ¬ K.Nonempty := by
    rintro ⟨i,hi⟩
    exact h ⟨(cover i hi).choose⟩
  rw [not_nonempty_iff_eq_empty.mp hk,card_empty]
  exact Nat.zero_le _

namespace Layout
variable (A : Layout n S)

def quadrant (i : ℕ) (p : Point) : Bits :=
  (decide (p.1 < A.R i false),decide (p.2 < A.R i true))

theorem quadrant_unique (hi : i ∈ S) (hh : h ∈ S)
    (hp : A.Body i p) (hq : A.Body h p) (he : A.quadrant i p = A.quadrant h p) : i = h := by
  by_contra ne
  have hs := A.sep i hi h hh ne
  have w1 := A.size i hi false
  have w2 := A.size i hi true
  have w3 := A.size h hh false
  have w4 := A.size h hh true
  have hx : p.1 < A.R i false ↔ p.1 < A.R h false := by
    simpa [quadrant] using congrArg Prod.fst he
  have hy : p.2 < A.R i true ↔ p.2 < A.R h true := by
    simpa [quadrant] using congrArg Prod.snd he
  unfold Body InBox at hp hq
  omega

abbrev Code := Bits × ℕ × Bits

def encodes (T : A.Paths) (f : Point) (i : ℕ) (z : Code) : Prop :=
  corner f z.1 ∈ verts n ∧
  ∃ p, A.Body i p ∧ T.tree.Above p (corner f z.1) ∧
    T.level (A.color p) = z.2.1 ∧ A.quadrant i p = z.2.2

theorem code_unique (T : A.Paths) (hi : i ∈ S) (hh : h ∈ S) (z : Code)
    (ci : A.encodes T f i z) (ch : A.encodes T f h z) : i = h := by
  obtain ⟨hv,p,hp,ap,lp,qp⟩ := ci
  obtain ⟨_,q,hq,aq,lq,qq⟩ := ch
  have he := T.same ap aq hv (lp.trans lq.symm)
  rcases A.cluster_shared hi hh hp hq he with h | h
  · exact h
  subst q
  exact A.quadrant_unique hi hh hp hq (qp.trans qq.symm)

def codes (k : ℕ) : Finset Code :=
  choices ×ˢ (Ico (4*k-2) (4*k+6) ×ˢ choices)

theorem count_codes (k : ℕ) : (codes k).card ≤ 128 := by
  rw [codes,card_product,card_product,count_choices,Nat.card_Ico]
  omega

theorem capacity (T : A.Paths) (hr : T.tree.root = (0,0)) (f : Point) (k : ℕ) :
    (S.filter fun i => f ∈ A.occurs T.tree i ∧ A.layer T i = k).card ≤ 128 := by
  refine le_trans (count_witnesses (codes k) _ (A.encodes T f) ?_ ?_) (count_codes k)
  · intro i hi
    obtain ⟨hi',hf,hk⟩ := mem_filter.mp hi
    have hn : f ≠ outside := fun e => A.no_outside T hr hi' (e ▸ hf)
    obtain ⟨p,hp,v,hv,ha,hf'⟩ := A.mem_occurs.mp hf
    obtain ⟨b,hb⟩ := choose_corner hf' hn
    refine ⟨(b,T.level (A.color p),A.quadrant i p),?_,?_⟩
    · apply mem_product.mpr
      refine ⟨in_choices _,mem_product.mpr ⟨mem_Ico.mpr ?_,in_choices _⟩⟩
      have hd := A.point_levels T hi' hp
      dsimp only [layer] at hk
      dsimp only
      omega
    · dsimp only [encodes]
      rw [hb]
      exact ⟨hv,p,hp,ha,rfl,rfl⟩
  intro i hi h hh z
  exact A.code_unique T (mem_filter.mp hi).1 (mem_filter.mp hh).1 z

theorem layered :
    ∃ H o j, Layered S (Touch A.L A.R) H o j 128 := by
  obtain ⟨T,hr⟩ := A.paths
  obtain ⟨U,D,adj,host⟩ := face_tree T.tree
  have h : ∃ H o, Layered S (Touch A.L A.R) H o (A.layer T) 128 :=
    D.toLayered (E := Touch A.L A.R) (S := S) (k := 128) (A.layer T) adj
    (A.occurs T.tree) (fun i _ => A.occurs_sub T.tree i)
    (fun _ hi => A.occurs_live T.tree hi)
    (fun i hi => A.occurs_connected (T := T.tree) (U := U) (i := i) host hi)
    (fun _ hi _ hh => A.occurs_share T.tree hi hh)
    (fun _ hi _ hh => A.layer_diff T hi hh)
    (fun f _ => A.capacity T hr f)
  obtain ⟨H,o,g⟩ := h
  exact ⟨H,o,A.layer T,g⟩

end Layout

theorem rectangleOrder {L R : Ends} (good : Rectangles S L R) :
    ∃ H o j, Layered S (Touch L R) H o j 128 := by
  obtain ⟨n,A,ht⟩ := draw good
  rw [ht]
  exact A.layered

end Net.Grid
