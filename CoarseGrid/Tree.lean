module

public import CoarseGrid.Children

@[expose] public section

/-!
# The finite hierarchy

Use the permitted height as recursion fuel. Proper descendants strictly
decrease rank, so a branch never runs out of fuel before reaching a leaf.
The two geometric invariants are closure under children and comparability
of intersecting bands with strictly increasing ranks.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.CoarseBuild.Axis

def tree (a : Axis) : ℕ → Span → Finset Span
  | 0, _ => ∅
  | n+1, I => insert I ((a.children I).biUnion (tree a n))

structure Branch (a : Axis) (I : Span) (F : Finset Span) : Prop where
  root : I ∈ F
  below : ∀ J ∈ F, J.within I
  publicEnds : ∀ J ∈ F, Ends a.G J
  closed : ∀ J ∈ F, a.children J ⊆ F
  comparable : ∀ J ∈ F, ∀ K ∈ F, Overlap J K →
    J = K ∨ (J.within K ∧ a.rank J < a.rank K) ∨ (K.within J ∧ a.rank K < a.rank J)

variable {a : Axis} {I J K : Span} {F : Finset Span} {n : ℕ}

lemma mem_tree : J ∈ a.tree (n+1) I ↔ J = I ∨ ∃ U ∈ a.children I, J ∈ a.tree n U := by
  rw [tree,mem_insert,mem_biUnion]

lemma Branch.nested (b : a.Branch I F) (u : J ∈ F) (v : K ∈ F)
    (fit : J.within K) (ne : J ≠ K) : a.rank J < a.rank K := by
  rcases b.comparable _ u _ v (overlap_of_within fit) with eq|s|s
  · exact (ne eq).elim
  · exact s.2
  · exact (ne (Sweep.span_antisymm fit s.1)).elim

lemma Branch.le (b : a.Branch I F) (m : J ∈ F) : a.rank J ≤ a.rank I := by
  by_cases e : J = I
  · exact e ▸ le_rfl
  · exact (b.nested m b.root (b.below _ m) e).le

lemma branch (h : a.Fits) (e : Ends a.G I) (room : a.rank I ≤ n) :
    a.Branch I (a.tree n I) := by
  induction n generalizing I with
  | zero => exact (Nat.not_succ_le_zero _ room).elim
  | succ n ih =>
    have sub (J) (m : J ∈ a.children I) : a.Branch J (a.tree n J) :=
      ih (child_public h e m) (Nat.le_of_lt_succ ((child_rank h m).trans_le room))
    have below (J U) (m : U ∈ a.children I) (j : J ∈ a.tree n U) :
        J.within I ∧ a.rank J < a.rank I :=
      ⟨strans ((sub U m).below _ j) (mem_children.mp m).2.2.1,
       lt_of_le_of_lt ((sub U m).le j) (child_rank h m)⟩
    refine ⟨mem_tree.mpr (.inl rfl),?_,?_,?_,?_⟩
    · intro J j
      rcases mem_tree.mp j with rfl|⟨U,m,v⟩
      · exact srefl _
      · exact (below J U m v).1
    · intro J j
      rcases mem_tree.mp j with rfl|⟨U,m,v⟩
      · exact e
      · exact (sub U m).publicEnds _ v
    · intro J j K k
      rcases mem_tree.mp j with rfl|⟨U,m,v⟩
      · exact mem_tree.mpr (.inr ⟨K,k,(sub K k).root⟩)
      · exact mem_tree.mpr (.inr ⟨U,m,(sub U m).closed _ v k⟩)
    · intro J j K k hit
      rcases mem_tree.mp j with rfl|⟨U,m,v⟩
      · rcases mem_tree.mp k with rfl|⟨V,t,w⟩
        · exact .inl rfl
        · exact .inr (.inr (below K V t w))
      rcases mem_tree.mp k with rfl|⟨V,t,w⟩
      · exact .inr (.inl (below J U m v))
      have same : U = V := by
        obtain ⟨x,xj,xk⟩ := hit
        exact child_overlap m t ⟨x,shup ((sub U m).below _ v) xj,
          shup ((sub V t).below _ w) xk⟩
      subst V
      exact (sub U m).comparable _ v _ w hit

lemma Branch.hierarchy (b : a.Branch I F) (h : a.Fits) (hd : a.k ≤ a.D) :
    Hierarchy a.D F a.rank a.G I := by
  refine ⟨b.root,fun J _ => (h.tall J).trans hd,fun _ _ => Nat.succ_pos _,
    b.publicEnds,?_,?_⟩
  · intro J j K k hit
    rcases b.comparable _ j _ k hit with rfl|s|s
    · exact .inl (srefl _)
    · exact .inl s.1
    · exact .inr s.1
  · intro J j cut
    have g := split h cut
    exact ⟨a.children J,a.lines J,g.count,g.line_count,g.internal,
      fun K k => ⟨b.closed _ j k,(g.child K k).2⟩,g.separated,g.cover⟩

end GridMW.CoarseBuild.Axis
