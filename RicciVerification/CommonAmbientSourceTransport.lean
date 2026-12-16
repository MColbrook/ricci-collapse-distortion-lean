module

public import RicciVerification.PointedMetricCoupling

/-! Exact invariance of the actual common-ambient radius-slack relation
under source isometric coordinate equivalence. The whole disjoint-union
metric is pulled back along the sum equivalence. Both source metrics,
the target metric, exact marks, radius and error are preserved. Canonical
Mathlib induced metrics and sum equivalences are reused (Apache2). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Geometry
noncomputable section

 theorem commonAmbient_transport_source {X X' Y : Type*}
    (dX : MetricSpace X) (dX' : MetricSpace X') (dY : MetricSpace Y) (e : X' ≃ X)
    (he : ∀x y,@dist X dX.toDist (e x) (e y)=@dist X' dX'.toDist x y)
    (x0 : X') (y0 : Y) {T ε : ℝ}
    (h : IsPointedCommonAmbientApproximation dX dY (e x0) y0 T ε) :
    IsPointedCommonAmbientApproximation dX' dY x0 y0 T ε := by
  obtain ⟨D,hDX,hDY,hmark,hX,hY⟩ := h
  let σ : X'⊕Y ≃ X⊕Y := Equiv.sumCongr e (Equiv.refl Y)
  let D' : MetricSpace (X'⊕Y) := @MetricSpace.induced (X'⊕Y) (X⊕Y) σ σ.injective D
  refine ⟨D',?_,?_,?_,?_,?_⟩
  · intro x y
    change @dist (X⊕Y) D.toDist (Sum.inl (e x)) (Sum.inl (e y))=@dist X' dX'.toDist x y
    exact (hDX (e x) (e y)).trans (he x y)
  · intro x y
    change @dist (X⊕Y) D.toDist (Sum.inr x) (Sum.inr y)=@dist Y dY.toDist x y
    exact hDY x y
  · exact hmark
  · intro x hx
    have hx' : @dist X dX.toDist (e x0) (e x)<T := by rw [he];exact hx
    obtain ⟨y,hy,hxy⟩ := hX (e x) hx'
    exact ⟨y,hy,hxy⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hY y hy
    refine ⟨e.symm x,?_,?_⟩
    · rw [←he x0 (e.symm x),e.apply_symm_apply]
      exact hx
    · change @dist (X⊕Y) D.toDist (Sum.inl (e (e.symm x))) (Sum.inr y)<ε
      simpa only [e.apply_symm_apply] using hxy

 theorem commonAmbient_transport_source_iff {X X' Y : Type*}
    (dX : MetricSpace X) (dX' : MetricSpace X') (dY : MetricSpace Y) (e : X' ≃ X)
    (he : ∀x y,@dist X dX.toDist (e x) (e y)=@dist X' dX'.toDist x y)
    (x0 : X') (y0 : Y) (T ε : ℝ) :
    IsPointedCommonAmbientApproximation dX' dY x0 y0 T ε ↔
      IsPointedCommonAmbientApproximation dX dY (e x0) y0 T ε := by
  have hinv : ∀x y,@dist X' dX'.toDist (e.symm x) (e.symm y)=@dist X dX.toDist x y := by
    intro x y
    simpa only [e.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  constructor
  · intro h
    apply commonAmbient_transport_source dX' dX dY e.symm hinv (e x0) y0
    simpa only [e.symm_apply_apply] using h
  · exact commonAmbient_transport_source dX dX' dY e he x0 y0

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.commonAmbient_transport_source
#print axioms RicciVerification.Geometry.commonAmbient_transport_source_iff