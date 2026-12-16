module

public import RicciVerification.MovingFiniteSphereLimit
public import RicciVerification.BlowdownSourceNormalization
public import RicciVerification.PointedMetricRecenter

/-! Arbitrary actual source basepoints in the finite positive-sphere
escaping regime. The proved surjective source isometry transports the
actual ball approximations, including exact marked points. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem arbitrary_escaping_finite_sphere_pointed_approximations {ι : Type*} {l : Filter ι}
    {scale : ι → ℝ} {p m : ℕ} (hp : p≠0) (q : ι → Cartesian.Space p m) {σ : ℝ}
    (hscale : Tendsto scale l atTop)
    (hescape : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/scale i) l (𝓝 σ))
    (hσ : 0<σ) {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      ∃ψ : Cartesian.Space p m → SphereProductSpace p m,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
          (sphereProductPathMetric hp m σ hσ) (q i) (sphereProductBasepoint p m) ψ T ε := by
  filter_upwards [escaping_finite_sphere_pointed_approximations (p := p) (m := m)
    hp hscale hescape hf hσ hT hε] with i hi hR
  obtain ⟨ψ,hψ⟩ := hi hR
  have hpoint : sourceNormalize (q i) (q i)=
      movingFullBasepoint p m (Real.sqrt (Cartesian.radiusSquared (q i))) := by
    rw [sourceNormalize_at_point]
    rfl
  exact ⟨ψ ∘ sourceNormalize (q i),Geometry.pointedApproximation_precompose
    (fullRescaledMetricSpace p m hR) (fullRescaledMetricSpace p m hR)
    (sphereProductPathMetric hp m σ hσ) (q i)
    (movingFullBasepoint p m (Real.sqrt (Cartesian.radiusSquared (q i))))
    (sphereProductBasepoint p m) (sourceNormalize (q i)) ψ
    hpoint (sourceNormalize_divided_distance hR (q i)) (sourceNormalize_surjective (q i)) hψ⟩

#print axioms arbitrary_escaping_finite_sphere_pointed_approximations
end
end RicciVerification.Blowdown
