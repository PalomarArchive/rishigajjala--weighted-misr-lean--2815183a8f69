module

public import MWISR.Interface

@[expose] public section

/-! Classification of intersecting pairs, including endpoint contacts and
rectangles of zero width or height. -/
namespace MWISR

def Box.corner (S T : Box) : Prop := S.X.EndIn T.X ∧ S.Y.EndIn T.Y

def Box.markIn (S T : Box) (y : ℝ) : Prop := S.X.EndIn T.X ∧ T.Y.Hit y

private theorem span_when_no_endpoint {I J : Seg} {z : ℝ}
    (hi : I.Hit z) (hj : J.Hit z) (hn : ¬ I.EndIn J) : I.Spans J :=
  ⟨lt_of_not_ge (fun e => hn (Or.inl ⟨e, hi.1.trans hj.2⟩)),
   lt_of_not_ge (fun e => hn (Or.inr ⟨hj.1.trans hi.2, e⟩))⟩

private theorem inner_hit {I J : Seg} {z : ℝ} (hs : I.Spans J) (hz : J.Hit z) :
    I.Hit z := ⟨hs.1.le.trans hz.1, hz.2.trans hs.2.le⟩

private theorem endpoint_of_span {I J : Seg} (hs : I.Spans J) : J.EndIn I :=
  Or.inl (inner_hit hs ⟨le_rfl, J.good⟩)

theorem Box.arrow_of_meets {S T : Box} (h : S.Meets T) (hc : ¬ S.corner T)
    (hi : ¬ T.Inside S) : ∃ d, S.Arrow T d := by
  obtain ⟨_, hs, ht⟩ := h
  by_cases hx : S.X.EndIn T.X
  · have hy := span_when_no_endpoint hs.2 ht.2 (fun hy => hc ⟨hx, hy⟩)
    exact ⟨true, hy, hx⟩
  · have hspan := span_when_no_endpoint hs.1 ht.1 hx
    by_cases hy : S.Y.EndIn T.Y
    · exact ⟨false, hspan, hy⟩
    · have hspan' := span_when_no_endpoint hs.2 ht.2 hy
      exact False.elim (hi fun _ hp => ⟨inner_hit hspan hp.1, inner_hit hspan' hp.2⟩)

theorem Box.cross_of_meets {S T : Box} (h : S.Meets T) (hc : ¬ S.corner T)
    (hc' : ¬ T.corner S) (d : Bool) : S.Cross T d ∨ T.Cross S d := by
  obtain ⟨_, hs, ht⟩ := h
  by_cases hx : S.X.EndIn T.X
  · have hy := span_when_no_endpoint hs.2 ht.2 (fun hy => hc ⟨hx, hy⟩)
    have hx' := span_when_no_endpoint ht.1 hs.1
      (fun hx' => hc' ⟨hx', endpoint_of_span hy⟩)
    cases d
    · exact Or.inr ⟨hx', hy⟩
    · exact Or.inl ⟨hy, hx'⟩
  · have hx' := span_when_no_endpoint hs.1 ht.1 hx
    have hy := span_when_no_endpoint ht.2 hs.2
      (fun hy => hc' ⟨endpoint_of_span hx', hy⟩)
    cases d
    · exact Or.inl ⟨hx', hy⟩
    · exact Or.inr ⟨hy, hx'⟩

theorem Box.arrow_of_cross {S T : Box} {d : Bool} (h : S.Cross T d) :
    S.Arrow T d :=
  ⟨h.1, endpoint_of_span h.2⟩

end MWISR
