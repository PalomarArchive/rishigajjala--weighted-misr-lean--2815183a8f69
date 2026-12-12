module

public import Faces.Parts
public import Faces.Replace

@[expose] public section

/-! Promote the least-ranked block in every exceptional component until
all remaining components attach safely to the current bag. -/
open Classical Finset PackingGrid
noncomputable section
namespace Faces
variable {D : Plane} {I J K : IDs} {i j k : ℕ} {p q r : Cell} {E G : Set Cell}

variable {X O A B : IDs} {rnk : ℕ → ℕ} {t low k n : ℕ}

def root (rnk : ℕ → ℕ) (I : IDs) :=
  if h : ∃ x ∈ I, ∀ y ∈ I, y ≠ x → rnk x < rnk y then h.choose else 0

theorem root_spec (hr : Net.Ranking (Contact D) X rnk t) (hx : I ⊆ X)
    (hn : I.Nonempty) (cn : Net.Connected (Contact D) I) :
    root rnk I ∈ I ∧ ∀ y ∈ I, y ≠ root rnk I → rnk (root rnk I) < rnk y := by
  have h := hr.2 I hx hn cn
  unfold root
  rw [dite_eq_left h]
  exact h.choose_spec

def badParts (D : Plane) (X O A : IDs) : Finset IDs :=
  (parts D (X \ A)).filter fun I => ¬Good D (A ∪ O) I

def Lower (D : Plane) (X O A : IDs) (rnk : ℕ → ℕ) (low : ℕ) : Prop :=
  ∀ I ∈ badParts D X O A, ∀ i ∈ I, low ≤ rnk i

def promote (D : Plane) (X O A : IDs) (rnk : ℕ → ℕ) :=
  A ∪ (badParts D X O A).image (root rnk)

theorem promote_in (D : Plane) (X O A : IDs) (rnk : ℕ → ℕ) :
    A ⊆ promote D X O A rnk := subset_union_left

theorem promote_sub (hr : Net.Ranking (Contact D) X rnk t) (sub : A ⊆ X) :
    promote D X O A rnk ⊆ X := by
  apply union_subset sub
  intro x hx
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
  have h := (mem_filter.mp hi).1
  have s := (part_sub h).trans sdiff_subset
  exact s (root_spec hr s (part_ne h) (part_conn h)).1

theorem promote_lower (hr : Net.Ranking (Contact D) X rnk t) (sub : A ⊆ X)
    (h : Lower D X O A rnk low) : Lower D X O (promote D X O A rnk) rnk (low+1) := by
  let B := promote D X O A rnk
  have ab : A ⊆ B := promote_in ..
  have bx : B ⊆ X := promote_sub hr sub
  have v : X \ B ⊆ X \ A := by
    intro x hx
    obtain ⟨z,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨z,fun k => n (ab k)⟩
  intro I hi i vi
  obtain ⟨small,bad⟩ := mem_filter.mp hi
  obtain ⟨J,large,inc,eq⟩ := part_larger small v
  have all : J ∈ badParts D X O A := by
    refine mem_filter.mpr ⟨large,?_⟩
    rintro ⟨s,good⟩
    have outside (j) (hj : j ∈ J) : j ∉ B := by
      intro hb
      rcases mem_union.mp hb with a|prom
      · exact (mem_sdiff.mp (part_sub large hj)).2 a
      obtain ⟨K,hk,rfl⟩ := mem_image.mp prom
      obtain ⟨hk,b⟩ := mem_filter.mp hk
      have mem := (root_spec hr ((part_sub hk).trans sdiff_subset) (part_ne hk) (part_conn hk)).1
      exact b ((part_eq large hk hj mem) ▸ (show Good D (A ∪ O) J from ⟨s,good⟩))
    have same := eq (fun j hj => mem_sdiff.mpr ⟨(mem_sdiff.mp (part_sub large hj)).1,outside j hj⟩)
    apply bad
    change Good D (B ∪ O) I
    rw [same]
    refine ⟨s,good.extend (union_subset_union ab Subset.rfl) ?_⟩
    intro j hj u hu e
    obtain ⟨m,y⟩ := mem_sdiff.mp hu
    have b : u ∈ B := (mem_union.mp m).resolve_right fun k => y (mem_union_right _ k)
    have u' : u ∈ X \ A := mem_sdiff.mpr ⟨bx b,fun k => y (mem_union_left _ k)⟩
    exact outside _ (part_closed large hj u' e) b
  have j := (root_spec hr ((part_sub large).trans sdiff_subset) (part_ne large) (part_conn large))
  have le := h _ all _ j.1
  have hi' : i ≠ root rnk J := fun eq' => (mem_sdiff.mp (part_sub small vi)).2
    (mem_union_right _ (mem_image.mpr ⟨J,all,eq'.symm⟩))
  exact Nat.succ_le_of_lt (le.trans_lt (j.2 i (inc vi) hi'))

theorem bagBound_mono : Monotone bagBound := by
  apply monotone_nat_of_le_succ
  intro i
  rw [bagBound]
  nlinarith [Nat.le_mul_self (bagBound i)]

theorem promote_bound (σ : Scene D (X ∪ O)) (sep : Disjoint X O) (o : O.card ≤ 1)
    (cn : Net.Connected (Contact D) X) (sub : A ⊆ X) (a : A.Nonempty)
    (bound : A.card + 1 ≤ bagBound k) :
    (promote D X O A rnk).card + 1 ≤ bagBound (k+1) := by
  let M := A ∪ O
  have no : Disjoint M (X \ A) := by
    apply disjoint_left.mpr
    intro i h g
    obtain ⟨x,n⟩ := mem_sdiff.mp g
    exact (mem_union.mp h).elim n (disjoint_left.mp sep x)
  have sig : Islands D (X ∪ O) M (parts D (X \ A)) :=
    parts_islands σ (union_subset_union sub Subset.rfl) (sdiff_subset.trans subset_union_left) no
  have inc : badParts D X O A ⊆ exceptions D M (parts D (X \ A)) := by
    intro I hi
    obtain ⟨h,n⟩ := mem_filter.mp hi
    obtain ⟨i,vi,j,vj,e⟩ := comp_touches cn sub a h
    by_contra bad
    exact n (sig.good h ⟨i,vi,j,mem_union_left _ vj,e⟩ bad)
  have b := (card_le_card inc).trans sig.exception_card
  have m : M.card ≤ bagBound k :=
    (card_union_le _ _).trans ((Nat.add_le_add_left o _).trans bound)
  have h0 : (promote D X O A rnk).card ≤ A.card + (badParts D X O A).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [bagBound]
  nlinarith [Nat.le_mul_self (bagBound k),Nat.mul_le_mul m m]

theorem stabilize (σ : Scene D (X ∪ O)) (sep : Disjoint X O) (o : O.card ≤ 1)
    (cn : Net.Connected (Contact D) X) (hr : Net.Ranking (Contact D) X rnk t)
    (sub : A ⊆ X) (a : A.Nonempty) (bound : A.card + 1 ≤ bagBound k)
    (h : Lower D X O A rnk low) (tick : t ≤ low + n) :
    ∃ B, A ⊆ B ∧ B ⊆ X ∧ B.card + 1 ≤ bagBound (k+n) ∧
      ∀ J ∈ parts D (X \ B), Good D (B ∪ O) J := by
  induction n generalizing A k low with
  | zero =>
    refine ⟨A,Subset.rfl,sub,bound,?_⟩
    intro I hi
    by_contra no
    obtain ⟨i,vi⟩ := part_ne hi
    have m := h _ (mem_filter.mpr ⟨hi,no⟩) _ vi
    have l := hr.1 _ (mem_sdiff.mp (part_sub hi vi)).1
    omega
  | succ n ih =>
    have old := promote_in D X O A rnk
    obtain ⟨C,bc,cx,w,done⟩ := ih (promote_sub hr sub) (a.mono old)
      (promote_bound σ sep o cn sub a bound) (promote_lower hr sub h) (by omega)
    have eq : k+1+n = k+(n+1) := by omega
    rw [eq] at w
    exact ⟨C,old.trans bc,cx,w,done⟩

end Faces
