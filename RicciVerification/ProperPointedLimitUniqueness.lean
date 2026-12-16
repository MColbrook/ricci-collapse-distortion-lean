module

public import RicciVerification.PointedApproximationLimit
public import RicciVerification.PointedMetricCouplingInverse
public import Mathlib.Tactic.Ring

/-! Marked uniqueness for proper targets of the exact radius-loss
common-ambient convergence criterion. The source has a fixed underlying
set with arbitrary varying ordinary metrics and marks. Actual target
comparisons are constructed through a common source at a sufficiently
large radius; no limit isometry or uniqueness statement is assumed. -/
@[expose] public section
open Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Geometry
noncomputable section

 theorem proper_common_ambient_limit_unique {ι X Y Z : Type*}
    [MetricSpace Y] [ProperSpace Y] [MetricSpace Z] [ProperSpace Z]
    (l : Filter ι) [l.NeBot] (dX : ι → MetricSpace X)
    (x0 : ι → X) (y0 : Y) (z0 : Z)
    (hY : ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i in l,IsPointedCommonAmbientApproximation (dX i) inferInstance (x0 i) y0 T ε)
    (hZ : ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i in l,IsPointedCommonAmbientApproximation (dX i) inferInstance (x0 i) z0 T ε) :
    ∃e : Y ≃ᵢ Z,e y0=z0 := by
  have hAY := (pointed_approximation_iff_common_ambient l dX
    (inferInstance : MetricSpace Y) x0 y0).mpr hY
  have hAZ := (pointed_approximation_iff_common_ambient l dX
    (inferInstance : MetricSpace Z) x0 z0).mpr hZ
  apply marked_isometry_equiv_of_pointed_approximations y0 z0
  intro R hR ε hε
  have hη : 0<ε/5 := by linarith only [hε]
  have hT : 0<R+10*(ε/5) := by linarith only [hR,hε]
  obtain ⟨i,⟨⟨f,hf⟩,⟨k,hk⟩⟩⟩ :=
    ((hAY (R+10*(ε/5)) hT (ε/5) hη).and (hAZ (R+10*(ε/5)) hT (ε/5) hη)).exists
  letI : MetricSpace X := dX i
  letI : PseudoMetricSpace X := (dX i).toPseudoMetricSpace
  letI : PseudoEMetricSpace X := (dX i).toPseudoEMetricSpace
  letI : UniformSpace X := (dX i).toUniformSpace
  obtain ⟨F,hF⟩ := pointed_comparison_of_shared_source (x0 i) y0 z0 f k hR hη hf hk
  have herror : 5*(ε/5)=ε := by ring
  exact ⟨F,by simpa only [herror] using hF⟩

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.proper_common_ambient_limit_unique
