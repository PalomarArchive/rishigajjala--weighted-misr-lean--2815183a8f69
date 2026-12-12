module

public import Inner.Comparison

@[expose] public section

/-!
# Noncontact of protected blocks

If two disjoint original intervals have contacting blocks, the facing
endpoints are nonpublic and no anchor lies strictly between them. On the
vertical axis this contradicts the public band ends. On the horizontal
axis the current rectangle attached to a nonpublic wall supplies the
missing anchor.
-/
open Classical Finset CutCount Bands
noncomputable section
namespace GridMW.Inner.Task

variable {t : Task} {H : IDSet} {C : Finset Box} {P R : Box} {a b : ℝ} {G : Finset ℝ}

lemma public_overlap (h : a ∈ G)
    (u : PackingGrid.lower G b ≤ PackingGrid.upper G a) : b < a := by
  by_contra! k
  exact (PackingGrid.equal_endpoints (le_antisymm (PackingGrid.ends_ordered G k) u)).1 h

lemma Comparison.vertical (c : t.Comparison H C) (v : t.Valid) (p : P ∈ C) (r : R ∈ C)
    (hit : PackingGrid.Contact t.plane (t.place P) (t.place R)) : Overlap P.Y R.Y := by
  have h : PackingGrid.lower t.Z.ay (t.rect (t.place P)).Y.lo ≤
      PackingGrid.upper t.Z.ay (t.rect (t.place R)).Y.hi ∧
      PackingGrid.lower t.Z.ay (t.rect (t.place R)).Y.lo ≤
      PackingGrid.upper t.Z.ay (t.rect (t.place P)).Y.hi := hit true
  rw [place_rect (c.grid p),place_rect (c.grid r)] at h
  exact overlap_of_bounds
    (public_overlap (v.z.tree.publicEnds _ (c.publicBox _ r).2.2.1).2 h.1)
    (public_overlap (v.z.tree.publicEnds _ (c.publicBox _ p).2.2.1).2 h.2)

lemma Comparison.horizontal (c : t.Comparison H C) (v : t.Valid) (p : P ∈ C) (r : R ∈ C)
    (ov : Overlap P.Y R.Y)
    (b : PackingGrid.lower t.Z.ax R.X.lo ≤ PackingGrid.upper t.Z.ax P.X.hi) :
    R.X.lo < P.X.hi := by
  by_contra! sep
  obtain ⟨no,_,eq⟩ :=
    PackingGrid.equal_endpoints (le_antisymm (PackingGrid.ends_ordered _ sep) b)
  obtain ⟨i,h,e,f⟩ := (c.right _ p).resolve_left no
  have gap : (t.A.rect i).X.hi ≤ R.X.lo := by
    by_contra! cross
    have x : (t.A.rect i).X.lo < R.X.hi := e.trans_lt (sep.trans_lt R.X.proper)
    obtain ⟨y,u,w⟩ := ov
    exact c.avoids R r i h
      (meet_of_overlap (overlap_of_bounds x cross) ⟨y,shup f u,w⟩)
  obtain ⟨z,hz,l,u⟩ := (v.z.heavy v.h v.b v.pos (c.heavy i h)).1
  exact (PackingGrid.grow hz (e.symm.trans_lt l).le (u.trans_le gap)).ne eq

lemma Comparison.independent (c : t.Comparison H C) (v : t.Valid) :
    Net.Independent (PackingGrid.Contact t.plane) (t.plan H C ∩ t.prot) := by
  intro n m k l ne hit
  obtain ⟨P,p,rfl⟩ := c.only_places m
  obtain ⟨R,r,rfl⟩ := c.only_places l
  have y := c.vertical v p r hit
  have x : PackingGrid.lower t.Z.ax (t.rect (t.place P)).X.lo ≤
      PackingGrid.upper t.Z.ax (t.rect (t.place R)).X.hi ∧
      PackingGrid.lower t.Z.ax (t.rect (t.place R)).X.lo ≤
      PackingGrid.upper t.Z.ax (t.rect (t.place P)).X.hi := hit false
  rw [place_rect (c.grid p),place_rect (c.grid r)] at x
  have cross := overlap_of_bounds (I := P.X) (J := R.X)
    (c.horizontal v r p (Sweep.over_symm y) x.1) (c.horizontal v p r y x.2)
  exact ne (congrArg t.place (c.pieces.apart _ p _ r (meet_of_overlap cross y)))

end GridMW.Inner.Task
