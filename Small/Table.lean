module

public import Small.Slice

@[expose] public section

/-!
# Finite table for the protected base case

There is one entry per window in every round. The next round considers
the empty packing, singletons, and the union of the two previous entries
on the two sides of each cut. We store one maximizer of protected profit.
-/
open Classical Finset CutCount
noncomputable section
namespace Short

variable {B : Problem} {D : PackingGrid.Plane} {U I V : Ids} {G : Grid}
  {rank : Span → ℕ} {t : Window} {c : Cut} {n : ℕ}

/-- All choices of at most one label. -/
def tiny (V : Ids) : Finset Ids := insert ∅ (V.image fun i => {i})

theorem mem_tiny : I ∈ tiny V ↔ I ⊆ V ∧ I.card ≤ 1 := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨empty_subset _,by simp⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨singleton_subset_iff.mpr hi,by simp⟩
  rintro ⟨s,k⟩
  by_cases z : I.card = 0
  · rw [card_eq_zero.mp z]
    exact mem_insert_self _ _
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show I.card = 1 by omega)
  exact mem_insert_of_mem (mem_image_of_mem (fun i => ({i} : Ids))
    (s (mem_singleton_self i)))

theorem tiny_card (V : Ids) : (tiny V).card ≤ V.card+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

namespace Table

def best (w : Layer.Profits) (L : Finset Ids) : Ids :=
  if h : L.Nonempty then (exists_max_image L (Layer.total w true) h).choose else ∅

theorem best_spec (w : Layer.Profits) {L : Finset Ids} (h : L.Nonempty) :
    best w L ∈ L ∧ ∀ I ∈ L, Layer.total w true I ≤ Layer.total w true (best w L) := by
  rw [best,dite_eq_left h]
  exact (exists_max_image L (Layer.total w true) h).choose_spec

abbrev Rows := Finset (Window × Ids)

def store (G : Grid) (f : Window → Ids) : Rows :=
  (windows G).image fun t => (t,f t)

def lookup (A : Rows) (t : Window) : Ids :=
  (A.filter fun p => p.1 = t).biUnion Prod.snd

theorem read {f : Window → Ids} (h : t ∈ windows G) : lookup (store G f) t = f t := by
  ext i
  constructor
  · intro hi
    obtain ⟨p,hp,ip⟩ := mem_biUnion.mp hi
    obtain ⟨inA,e⟩ := mem_filter.mp hp
    obtain ⟨t',_,rfl⟩ := mem_image.mp inA
    change t' = t at e
    subst t'
    exact ip
  intro hi
  exact mem_biUnion.mpr ⟨(t,f t),
    mem_filter.mpr ⟨mem_image_of_mem (fun u => (u,f u)) h,rfl⟩,hi⟩

def fitsList (B : Problem) (V : Ids) (t : Window) : Ids :=
  V.filter fun i => Fits t (B.rect i)

def options (B : Problem) (V : Ids) (G : Grid) (A : Rows) (t : Window) :=
  tiny (fitsList B V t) ∪
    (cuts G).image fun c => lookup A (low t c) ∪ lookup A (high t c)

def build (B : Problem) (V : Ids) (G : Grid) : ℕ → Rows
  | 0 => store G fun t => best B.w (tiny (fitsList B V t))
  | n+1 =>
    let A := build B V G n
    store G fun t => best B.w (options B V G A t)

theorem build_card (B : Problem) (V : Ids) (G : Grid) (n : ℕ) :
    (build B V G n).card ≤ (windows G).card := by
  cases n <;> rw [build] <;> exact card_image_le

theorem options_card (B : Problem) (V : Ids) (G : Grid) (A : Rows) (t : Window) :
    (options B V G A t).card ≤ V.card + 1 + ((G false).card + (G true).card) :=
  (card_union_le _ _).trans
    (Nat.add_le_add ((tiny_card _).trans (Nat.add_le_add_right
      (card_le_card (filter_subset _ _)) 1)) (card_image_le.trans (cuts_card G)))

theorem fits_sub (B : Problem) (V : Ids) (t : Window) : fitsList B V t ⊆ V :=
  filter_subset _ _

theorem tiny_legal (B : Problem) (V : Ids) : Legal B V (tiny V) := by
  intro I hi
  obtain ⟨s,k⟩ := mem_tiny.mp hi
  exact ⟨s,pack_small B k⟩

theorem legal (B : Problem) (V : Ids) {G : Grid} (n : ℕ) (h : t ∈ windows G) :
    lookup (build B V G n) t ⊆ fitsList B V t ∧ Pack B (lookup (build B V G n) t) := by
  induction n generalizing t with
  | zero =>
    rw [build,read h]
    exact tiny_legal _ _ _ (best_spec _ ⟨∅,mem_insert_self _ _⟩).1
  | succ n ih =>
    rw [build,read h]
    let A := build B V G n
    have ok : Legal B (fitsList B V t) (options B V G A t) := by
      intro I hi
      rcases mem_union.mp hi with e | e
      · exact tiny_legal _ _ _ e
      obtain ⟨c,hc,rfl⟩ := mem_image.mp e
      obtain ⟨s,p⟩ := ih (low_grid h hc)
      obtain ⟨u,q⟩ := ih (high_grid h hc)
      have sep : Separate B (lookup A (low t c)) (lookup A (high t c)) :=
        sides_apart (c := c)
          (fun _ hi => (fits_low.mp (mem_filter.mp (s hi)).2).2)
          (fun _ hi => (fits_high.mp (mem_filter.mp (u hi)).2).2)
      refine ⟨union_subset ?_ ?_,sep.packed p q⟩
      · intro i hi
        obtain ⟨m,f⟩ := mem_filter.mp (s hi)
        exact mem_filter.mpr ⟨m,(fits_low.mp f).1⟩
      intro i hi
      obtain ⟨m,f⟩ := mem_filter.mp (u hi)
      exact mem_filter.mpr ⟨m,(fits_high.mp f).1⟩
    exact ok _ (best_spec _ ⟨∅,mem_union_left _ (mem_insert_self _ _)⟩).1

theorem optimum (b : Valid B D U rank) (sub : V ⊆ U ∩ B.prot)
    (g : On B G V) (h : t ∈ windows G) (s : I ⊆ fitsList B V t)
    (p : Pack B I) (small : I.card ≤ n+1) :
    Layer.total B.w true I ≤ Layer.total B.w true (lookup (build B V G n) t) := by
  induction n generalizing t I with
  | zero =>
    rw [build,read h]
    have e := mem_tiny.mpr (show I ⊆ fitsList B V t ∧ I.card ≤ 1 from ⟨s,small⟩)
    exact (best_spec _ ⟨I,e⟩).2 I e
  | succ n ih =>
    rw [build,read h]
    let A := build B V G n
    have max := (best_spec B.w (show (options B V G A t).Nonempty from
      ⟨∅,mem_union_left _ (mem_insert_self _ _)⟩)).2
    by_cases k : I.card ≤ 1
    · exact max I (mem_union_left _ (mem_tiny.mpr ⟨s,k⟩))
    have iv := s.trans (fits_sub _ _ _)
    obtain ⟨c,hc,d⟩ := guillotine b (iv.trans sub) (g.sub iv) p (lt_of_not_ge k)
    obtain ⟨L,H,eq,l,r,lowL,highH⟩ := d.parts
    have left : L ⊆ I := eq ▸ subset_union_left
    have right : H ⊆ I := eq ▸ subset_union_right
    have lf : L ⊆ fitsList B V (low t c) := by
      intro i hi
      obtain ⟨a,f⟩ := mem_filter.mp (s (left hi))
      exact mem_filter.mpr ⟨a,fits_low.mpr ⟨f,lowL i hi⟩⟩
    have rf : H ⊆ fitsList B V (high t c) := by
      intro i hi
      obtain ⟨a,f⟩ := mem_filter.mp (s (right hi))
      exact mem_filter.mpr ⟨a,fits_high.mpr ⟨f,highH i hi⟩⟩
    have u := ih (low_grid h hc) lf (p.mono left) (by omega)
    have v := ih (high_grid h hc) rf (p.mono right) (by omega)
    have la := (legal B V n (low_grid h hc)).1
    have ha := (legal B V n (high_grid h hc)).1
    have sep : Separate B (lookup A (low t c)) (lookup A (high t c)) :=
      sides_apart (c := c)
        (fun _ hi => (fits_low.mp (mem_filter.mp (la hi)).2).2)
        (fun _ hi => (fits_high.mp (mem_filter.mp (ha hi)).2).2)
    apply le_trans _ (max _ (mem_union_right _ (mem_image_of_mem
      (fun x => lookup A (low t x) ∪ lookup A (high t x)) hc)))
    rw [← eq,total_add _ _ (sides_apart lowL highH).disjoint,total_add _ _ sep.disjoint]
    exact Nat.add_le_add u v

end Table
end Short
