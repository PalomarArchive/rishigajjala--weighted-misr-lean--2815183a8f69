module

public import AxisParallelGuillotineCuts.Analysis.Prefix
public import AxisParallelGuillotineCuts.Analysis.Knots
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Rev

@[expose] public section

namespace AxisParallelGuillotineCuts.Guillotine
noncomputable section
open Classical

/-- An actual copy of the input in the open host box, with prescribed prices. -/
structure PlacedCopy (F : Finset Box) (host : Box) (J : Fin (g F) → PriceInterval)
    (C : Finset Box) : Prop where
  packing : Packing F → Packing C
  card_eq : C.card = F.card
  opt_eq : g C = g F
  inside : ∀ r ∈ C, host.left < r.left ∧ r.right < host.right ∧
    host.bot < r.bot ∧ r.top < host.top
  loss : ∀ (S : Finset Box), S ⊆ C → Slicable (fun r => r ∈ S) →
    ∀ H : Finset (Fin (g F)),
    (∀ i ∈ H, ∃ x, (J i).Hit x ∧ ∀ r ∈ S, r.right ≤ x ∨ x ≤ r.left) →
    S.card + H.card ≤ g F

private theorem strict_bounds (E : Finset ℝ) :
    ∃ a b : ℝ, a < b ∧ ∀ e ∈ E, a < e ∧ e < b := by
  let U := insert 0 E
  have hz : (0 : ℝ) ∈ U := Finset.mem_insert_self _ _
  have hn : U.Nonempty := ⟨0,hz⟩
  refine ⟨U.min' hn - 1, U.max' hn + 1, ?_, ?_⟩
  · linarith [Finset.min'_le U 0 hz, Finset.le_max' U 0 hz]
  · intro e he
    have hm : e ∈ U := Finset.mem_insert_of_mem he
    constructor <;> linarith [Finset.min'_le U e hm, Finset.le_max' U e hm]

/-- Map ordered source intervals to ordered target intervals and fix the requested
images of two outside anchors, in a single monotone change of coordinates. -/
private theorem interval_warp {k : ℕ} (A B : Fin k → PriceInterval) (a b c d : ℝ)
    (ab : a < b) (cd : c < d)
    (src : ∀ i, a < (A i).lo ∧ (A i).hi < b)
    (dst : ∀ i, c < (B i).lo ∧ (B i).hi < d)
    (os : ∀ i j, i < j → (A i).hi < (A j).lo)
    (ot : ∀ i j, i < j → (B i).hi < (B j).lo) :
    ∃ f : ℝ ≃o ℝ, f a = c ∧ f b = d ∧
      ∀ i, f (A i).lo = (B i).lo ∧ f (A i).hi = (B i).hi := by
  let pairs (i : Fin k) : List (ℝ × ℝ) :=
    [((A i).lo,(B i).lo), ((A i).hi,(B i).hi)]
  let indices := List.ofFn (fun i : Fin k => i)
  let mid := indices.flatMap pairs
  let R (p q : ℝ × ℝ) := p.1 < q.1 ∧ p.2 < q.2
  have bracket (i : Fin k) (p : ℝ × ℝ) (hp : p ∈ pairs i) :
      (A i).lo ≤ p.1 ∧ p.1 ≤ (A i).hi ∧ (B i).lo ≤ p.2 ∧ p.2 ≤ (B i).hi := by
    rcases (show p = _ ∨ p = _ by simpa [pairs] using hp) with rfl | rfl <;>
      simp [(A i).pos.le, (B i).pos.le]
  have ord : mid.Pairwise R := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      simp [pairs,R,(A i).pos,(B i).pos]
    · apply List.pairwise_ofFn.mpr
      intro i j hij p hp q hq
      have hp' := bracket i p hp
      have hq' := bracket j q hq
      exact ⟨lt_of_le_of_lt hp'.2.1 ((os i j hij).trans_le hq'.1),
        lt_of_le_of_lt hp'.2.2.2 ((ot i j hij).trans_le hq'.2.2.1)⟩
  have bounds (p : ℝ × ℝ) (hp : p ∈ mid) : R (a,c) p ∧ R p (b,d) := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    have z := bracket i p hi
    exact ⟨⟨(src i).1.trans_le z.1,(dst i).1.trans_le z.2.2.1⟩,
      ⟨lt_of_le_of_lt z.2.1 (src i).2, lt_of_le_of_lt z.2.2.2 (dst i).2⟩⟩
  let K := (a,c) :: (mid ++ [(b,d)])
  have allOrd : K.Pairwise R := by
    apply List.pairwise_cons.mpr
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hm | hb
      · exact (bounds _ hm).1
      · obtain rfl : q = (b,d) := by simpa using hb
        exact ⟨ab,cd⟩
    · apply List.pairwise_append.mpr
      refine ⟨ord,by simp,?_⟩
      intro p hp q hq
      obtain rfl : q = (b,d) := by simpa using hq
      exact (bounds _ hp).2
  obtain ⟨f,hf⟩ := interpolate_knots K.reverse (List.pairwise_reverse.mpr allOrd)
  have fixed (p : ℝ × ℝ) (hp : p ∈ K) : f p.1 = p.2 := hf p (by simpa using hp)
  refine ⟨f, fixed (a,c) (by simp [K]), fixed (b,d) (by simp [K]), ?_⟩
  intro i
  have hm (p : ℝ × ℝ) (hp : p ∈ pairs i) : p ∈ K := by
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,hp⟩
  exact ⟨fixed ((A i).lo,(B i).lo) (hm _ (by simp [pairs])),
    fixed ((A i).hi,(B i).hi) (hm _ (by simp [pairs]))⟩

private theorem map_packing (f h : ℝ ≃o ℝ) {F : Finset Box} (pf : Packing F) :
    Packing (F.image (mapBox f h)) := by
  intro q hq r hr neq
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
  rcases pf s hs t ht (fun e => neq (congrArg _ e)) with hx | hx | hy | hy
  · exact Or.inl (f.strictMono hx)
  · exact Or.inr (Or.inl (f.strictMono hx))
  · exact Or.inr (Or.inr (Or.inl (h.strictMono hy)))
  · exact Or.inr (Or.inr (Or.inr (h.strictMono hy)))

/-- Place a copy inside any open host with arbitrary ordered price intervals. -/
theorem placeCopy (F : Finset Box) (host : Box) (J : Fin (g F) → PriceInterval)
    (inside : ∀ i, host.left < (J i).lo ∧ (J i).hi < host.right)
    (ord : ∀ i j, i < j → (J i).hi < (J j).lo) : ∃ C, PlacedCopy F host J C := by
  obtain ⟨cert⟩ := priceCertificate_nonempty F
  let X := F.image Rect.left ∪ F.image Rect.right
  let Y := F.image Rect.bot ∪ F.image Rect.top
  obtain ⟨a,b,ab,hx⟩ := strict_bounds X
  obtain ⟨u,v,uv,hy⟩ := strict_bounds Y
  have rx (r : Box) (hr : r ∈ F) : a < r.left ∧ r.right < b :=
    ⟨(hx r.left (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))).1,
      (hx r.right (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))).2⟩
  have ry (r : Box) (hr : r ∈ F) : u < r.bot ∧ r.top < v :=
    ⟨(hy r.bot (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))).1,
      (hy r.top (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))).2⟩
  have src (i : Fin (g F)) : a < (cert.interval i).lo ∧ (cert.interval i).hi < b := by
    obtain ⟨⟨s,hs,sl⟩,⟨t,ht,th⟩⟩ := cert.inside_span i
    exact ⟨(rx s hs).1.trans sl, th.trans (rx t ht).2⟩
  obtain ⟨f,fa,fb,price⟩ := interval_warp cert.interval J a b host.left host.right
    ab host.width_pos src inside cert.ordered ord
  obtain ⟨h,hh⟩ := interpolate_knots [(v,host.top),(u,host.bot)]
    (by simp [uv,host.height_pos])
  have hu : h u = host.bot := hh (u,host.bot) (by simp)
  have hv : h v = host.top := hh (v,host.top) (by simp)
  let C := F.image (mapBox f h)
  refine ⟨C, map_packing f h,
    Finset.card_image_of_injective _ (orderBoxEquiv f h).injective, g_mapBox _ _ F, ?_, ?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    change host.left < f r.left ∧ f r.right < host.right ∧ host.bot < h r.bot ∧ h r.top < host.top
    rw [← fa, ← fb, ← hu, ← hv]
    exact ⟨f.strictMono (rx r hr).1, f.strictMono (rx r hr).2,
      h.strictMono (ry r hr).1, h.strictMono (ry r hr).2⟩
  · intro S sub saved H hits
    let V := S.image (mapBox f.symm h.symm)
    have vsub : V ⊆ F := by
      intro r hr
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (sub hq)
      have ident : mapBox f.symm h.symm (mapBox f h t) = t := (orderBoxEquiv f h).left_inv t
      simpa only [ident] using ht
    have vsave : Slicable (fun r => r ∈ V) := by
      have eq : imageFamily (mapBox f.symm h.symm) (fun r => r ∈ S) = (fun r => r ∈ V) := by
        funext r
        simp only [V, imageFamily, Finset.mem_image]
      exact eq ▸ slicable_mapBox f.symm h.symm saved
    have vhit (i : Fin (g F)) (hi : i ∈ H) :
        ∃ y, (cert.interval i).Hit y ∧ ∀ r ∈ V, r.right ≤ y ∨ y ≤ r.left := by
      obtain ⟨x,xx,avoid⟩ := hits i hi
      obtain ⟨eqlo,eqhi⟩ := price i
      refine ⟨f.symm x, ⟨?_,?_⟩, ?_⟩
      · simpa only [← eqlo, OrderIso.symm_apply_apply] using f.symm.strictMono xx.1
      · simpa only [← eqhi, OrderIso.symm_apply_apply] using f.symm.strictMono xx.2
      · intro r hr
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
        exact (avoid q hq).imp (fun z => f.symm.monotone z) (fun z => f.symm.monotone z)
    have budget := cert.loss V vsub vsave H vhit
    have cv : V.card = S.card :=
      Finset.card_image_of_injective _ (orderBoxEquiv f.symm h.symm).injective
    simpa only [cv] using budget

/-- The distances along a leftward rail are listed in decreasing horizontal order. -/
theorem placeCopy_desc (F : Finset Box) (host : Box) (J : Fin (g F) → PriceInterval)
    (inside : ∀ i, host.left < (J i).lo ∧ (J i).hi < host.right)
    (ord : ∀ i j, i < j → (J j).hi < (J i).lo) : ∃ C, PlacedCopy F host J C := by
  let B (i : Fin (g F)) := J i.rev
  obtain ⟨C,pc⟩ := placeCopy F host B (fun i => inside i.rev)
    (fun i j h => ord j.rev i.rev (Fin.rev_lt_rev.mpr h))
  refine ⟨C, pc.packing, pc.card_eq, pc.opt_eq, pc.inside, ?_⟩
  intro S sub slices H hits
  have capped := pc.loss S sub slices (H.map Fin.revPerm.toEmbedding) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa [B,Fin.revPerm] using hits j hj)
  simpa using capped

end
end AxisParallelGuillotineCuts.Guillotine
