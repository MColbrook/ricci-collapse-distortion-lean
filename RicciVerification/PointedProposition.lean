module

public import RicciVerification.CompactSubmissionStatement
public import RicciVerification.CompactNormalizedGeometry
public import RicciVerification.PointedContinuation
public import RicciVerification.PointedBasepoint
public import RicciVerification.PointedFiniteTransfer
import Mathlib.Tactic.NormNum

/-! Concrete full geometric and asymptotic conclusion of source
Proposition 5.1. Every clause below uses the same explicit compact
metric family and the same pointed maps. Smooth convergence is spelled
out by actual native inverse charts and uniform convergence of every
spatial derivative of the full tensor. Ambient bounded-ball and exact
growing finite-set distances are retained, including the fixed basepoint.
This component does not formalize the separate sharper auxiliary volume
rate used in the paper's proof, or other numbered results. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem full_source_proposition_5_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    (∀ S : ℝ, ∀ hS : 16 ≤ S,
      let hs : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hS
      CompactSubmission.IsPaperMetric S (Compact.riemannianMetric p m S hs)
          (Compact.pathMetricSpace p m S hs) ∧
      CompactSubmission.HasRicciLower (Compact.riemannianMetric p m S hs) (1/(2*S^2)) ∧
      Real.pi*S ≤ Compact.compactDiameter (p := p) (m := m) hs ∧
      Compact.compactDiameter (p := p) (m := m) hs ≤
        Real.pi*Real.sqrt (2*((p+2*m+2:ℝ)-1))*S) ∧
    (∀ S : ℝ, ∀ hs : 0 < S,
      CompactSubmission.IsDiameterNormalization (Compact.riemannianMetric p m S hs)
        (Compact.normalizedRiemannianMetric p m S hs)
        (Compact.pathMetricSpace p m S hs) (Compact.normalizedMetricSpace p m S hs)) ∧
    Tendsto (Compact.normalizedTotalVolume p m) atTop (𝓝 0) ∧
    Tendsto (Compact.normalizedGHDistance p m) atTop (𝓝 0) ∧
    (∀ S : ℝ, ∀ hs : 0 < S, sphereMap p m S hs 0=sphereBasepoint p m) ∧
    (∀ i : ℕ, ∀ K : Set (Cartesian.Space p m), IsCompact K →
      TendstoUniformlyOn (fun S : ℝ => iteratedFDeriv ℝ i (@pullbackTensor p m S))
        (iteratedFDeriv ℝ i (@Cartesian.metricTensor p m)) atTop K) ∧
    (∀ U : Set (Cartesian.Space p m), IsOpen U → IsCompact (closure U) →
      ∀ᶠ S : ℝ in atTop, ∀ hs : 0 < S,
        ∃ e : PartialDiffeomorph 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m)
            (Cartesian.Space p m) (Compact.Manifold p m) ∞,
          e.source=U ∧ (fun q => e q)=sphereMap p m S hs) ∧
    (∀ T ε : ℝ, 0 < T → 0 < ε →
      ∀ᶠ S : ℝ in atTop, ∀ hs : 0 < S,
        ∀ x ∈ @Metric.closedBall (Cartesian.Space p m)
          (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 T,
        ∀ y ∈ @Metric.closedBall (Cartesian.Space p m)
          (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace 0 T,
        @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hs).toDist
            (sphereMap p m S hs x) (sphereMap p m S hs y) ≤
          (1+ε)*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y ∧
        @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y ≤
          (1+ε)*@dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hs).toDist
            (sphereMap p m S hs x) (sphereMap p m S hs y)) ∧
    (∀ T ε : ℝ, 0 < T → 0 < ε →
      ∀ᶠ S : ℝ in atTop, ∀ hs : 0 < S, ∀ y : Compact.Manifold p m,
        @dist (Compact.Manifold p m) (Compact.pathMetricSpace p m S hs).toDist
          (sphereMap p m S hs 0) y ≤ T →
        ∃ x : Cartesian.Space p m,
          @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist 0 x ≤ (1+ε)*T ∧
            sphereMap p m S hs x=y) ∧
    (∀ D : ℝ, 1 < D →
      ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
        ∃ (f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
            q=LatticeData.dilatedPoint p n h} ↪ Compact.Manifold p m) (a : ℝ),
          0 < a ∧
          (∀ x, f x=sphereMap p m (growingCap n) (growingCap_pos hn) x.val) ∧
          (∀ x, (f x).1=(sphereBasepoint p m).1) ∧
          ∀ x y, a*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val ≤
              @dist (Compact.Manifold p m)
                (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist (f x) (f y) ∧
            @dist (Compact.Manifold p m)
                (Compact.pathMetricSpace p m (growingCap n) (growingCap_pos hn)).toDist (f x) (f y) ≤
              D*a*@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x.val y.val) := by
  refine ⟨?_,?_,Compact.normalizedTotalVolume_tendsto p m,
    Compact.normalizedGHDistance_tendsto p m (by omega),sphereMap_zero p m,
    ?_,?_,?_,?_,?_⟩
  · intro S hS
    have hs : 0 < S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hS
    exact ⟨CompactSubmission.actual_isPaperMetric p m hs,Compact.riemannianMetric_ricci_lower hS hp hm,
      Compact.compactDiameter_lower hs,Compact.diameter_upper hS hp hm⟩
  · exact fun S hs => CompactSubmission.actual_isDiameterNormalization p m hs
  · exact fun i K hK => pullbackTensor_smooth_limit i hK
  · exact fun U hU hcl => sphereMap_eventually_partialDiffeomorph_on_open hU hcl
  · exact fun T ε hT hε => sphereMap_eventually_ambient_dist_bounds hT hε
  · exact fun T ε hT hε => sphereMap_eventually_ball_coverage hT hε
  · exact fun D hD => source_configuration_eventually_embedding_distortion hp hm hD

#print axioms full_source_proposition_5_1

end
end RicciVerification.Pointed
