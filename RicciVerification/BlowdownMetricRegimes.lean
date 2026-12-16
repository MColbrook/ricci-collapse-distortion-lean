module

public import RicciVerification.BlowdownSphereRegimes
public import RicciVerification.MovingBlowdownCollapsedLimit
public import RicciVerification.MovingFiniteSphereLimit
public import RicciVerification.InfiniteMovingLimit

/-! Actual metric realizability of the three escaping sphere regimes in
source Proposition 6.1, lines 751–759. The paper's exact radii R^(3/2),
sigma^2 R^2 and R^3 are retained, together with the actual full source
metric and the literal limiting metrics. Scalar limits are combined with
proved actual ambient pointed approximations; no metric-limit conclusion
is supplied as an assumption. Root AI assembly reuses the separately
reviewed scalar and geometric modules, with their library attribution. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem three_sphere_metric_regimes {p m : ℕ} (hp : p≠0) (σ : ℝ) (hσ : 0<σ)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    (∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      ∃ψ : Cartesian.Space p m → FlatSpace m,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
          (inferInstance : MetricSpace (FlatSpace m))
          (movingFullBasepoint p m (R^((3 : ℝ)/2))) 0 ψ T ε) ∧
    (∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      ∃ψ : Cartesian.Space p m → SphereProductSpace p m,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
          (sphereProductPathMetric hp m σ hσ)
          (movingFullBasepoint p m (σ^2*R^2)) (sphereProductBasepoint p m) ψ T ε) ∧
    (∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      ∃ψ : Cartesian.Space p m → InfiniteFlatSpace p m,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
          (inferInstance : MetricSpace (InfiniteFlatSpace p m))
          (movingFullBasepoint p m (R^3)) 0 ψ T ε) := by
  obtain ⟨⟨h0a,h0b⟩,⟨⟨hσa,hσb⟩,⟨hInfa,hInfb⟩⟩⟩ := three_sphere_regimes σ hσ
  refine ⟨?_,?_,?_⟩
  · filter_upwards [full_escaping_collapsed_pointed_approximations (p := p) (m := m)
      hp tendsto_id h0a h0b hT hε] with R hi hR
    exact ⟨movingFullToFlat (R^((3 : ℝ)/2)) R,hi hR⟩
  · exact escaping_finite_sphere_pointed_approximations hp tendsto_id hσa hσb hσ hT hε
  · exact escaping_infinite_sphere_pointed_approximations tendsto_id hInfa hInfb hT hε

#print axioms three_sphere_metric_regimes
end
end RicciVerification.Blowdown