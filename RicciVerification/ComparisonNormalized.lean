module

public import RicciVerification.ComparisonRicciLower
public import RicciVerification.ComparisonSectional
public import RicciVerification.ComparisonMeridian
public import RicciVerification.MetricRescalingCompatibility
public import RicciVerification.MetricRescaleDiameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Diameter-one normalization of the exact comparison k_S, with actual
smooth metric/path-distance compatibility, completeness and curvature. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

def compactDiameter {p m : ℕ} {S : ℝ} (hS : 0 < S) : ℝ :=
  @Metric.diam (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace Set.univ

theorem compactDiameter_lower {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    Real.pi*S ≤ compactDiameter (p := p) (m := m) hS := diameter_lower hS

theorem compactDiameter_pos {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    0 < compactDiameter (p := p) (m := m) hS :=
  (mul_pos Real.pi_pos hS).trans_le (compactDiameter_lower hS)

@[instance_reducible] def normalizedMetricSpace (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    MetricSpace (Manifold p m) :=
  Geometry.dividedMetric (pathMetricSpace p m S hS) (compactDiameter (p := p) (m := m) hS)
    (compactDiameter_pos (p := p) (m := m) hS)

theorem normalizedMetricSpace_topology (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    (normalizedMetricSpace p m S hS).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Manifold p m)) := rfl

theorem normalizedMetricSpace_diam (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    @Metric.diam (Manifold p m) (normalizedMetricSpace p m S hS).toPseudoMetricSpace Set.univ = 1 := by
  have hc : @CompactSpace (Manifold p m)
      (pathMetricSpace p m S hS).toUniformSpace.toTopologicalSpace := inferInstance
  change @Metric.diam (Manifold p m)
    (Geometry.dividedMetric (pathMetricSpace p m S hS) (compactDiameter (p := p) (m := m) hS)
      (compactDiameter_pos (p := p) (m := m) hS)).toPseudoMetricSpace Set.univ = 1
  rw [Geometry.dividedMetric_diam_univ]
  · exact div_self (compactDiameter_pos (p := p) (m := m) hS).ne'
  · exact hc

theorem normalizedMetricSpace_complete (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    @CompleteSpace (Manifold p m) (normalizedMetricSpace p m S hS).toUniformSpace := by
  letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hS
  letI : CompactSpace (Manifold p m) := inferInstance
  infer_instance

def normalizedRiemannianMetric (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (model p m) ∞
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
  MetricScaling.rescale (riemannianMetric p m S hS)
    (((compactDiameter (p := p) (m := m) (S := S) hS)⁻¹)^2)
    (sq_pos_of_pos (inv_pos.mpr (compactDiameter_pos (p := p) (m := m) (S := S) hS)))

theorem normalizedRiemannianMetric_inner {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (u v : TangentSpace (model p m) q) :
    (normalizedRiemannianMetric p m S hS).inner q u v =
      (((compactDiameter (p := p) (m := m) (S := S) hS)⁻¹)^2)*
        (riemannianMetric p m S hS).inner q u v := by
  exact MetricScaling.rescale_inner _ _ _ _ _

/-- The actual smooth diameter-normalized source metric has Ricci at
least (pi^2/2)g, including both poles. -/
theorem normalizedRiemannianMetric_ricci_lower {S : ℝ} {p m : ℕ} (hS : 1 ≤ S)
    (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      (Real.pi^2/2)*(normalizedRiemannianMetric p m S (by linarith)).inner q u u ≤
        (normalizedRiemannianMetric p m S (by linarith)).ricciTensor q u u := by
  have hs : 0 < S := by linarith
  let D : ℝ := compactDiameter (p := p) (m := m) (S := S) hs
  have hd : 0 < D := compactDiameter_pos (p := p) (m := m) (S := S) hs
  have hdlo : Real.pi*S ≤ D := compactDiameter_lower (p := p) (m := m) (S := S) hs
  have hc : 0 < (D⁻¹)^2 := sq_pos_of_pos (inv_pos.mpr hd)
  have hcoef : Real.pi^2/2 ≤ (1/(2*S^2))/((D⁻¹)^2) := by
    have he : (1/(2*S^2))/((D⁻¹)^2) = D^2/(2*S^2) := by field_simp [hd.ne', hs.ne']
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < 2*S^2)).mpr
    have hsq := pow_le_pow_left₀ (mul_pos Real.pi_pos hs).le hdlo 2
    nlinarith
  have hb := MetricScaling.rescale_ricci_lower (riemannianMetric p m S hs) hc
    (riemannianMetric_ricci_lower hS hp hm)
  intro q u
  have hnonneg : 0 ≤ (normalizedRiemannianMetric p m S hs).inner q u u := by
    letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
      ⟨(normalizedRiemannianMetric p m S hs).toRiemannianMetric⟩
    change 0 ≤ inner ℝ u u
    exact real_inner_self_nonneg
  exact (mul_le_mul_of_nonneg_right hcoef hnonneg).trans (hb q u)

/-- The actual intrinsic extended distance is divided by the actual
diameter, independently of any chosen external metric-space presentation. -/
theorem normalizedRiemannianMetric_intrinsicEDist {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (x y : Manifold p m) :
    MetricScaling.intrinsicEDist (normalizedRiemannianMetric p m S hS) x y =
      ENNReal.ofReal ((compactDiameter (p := p) (m := m) (S := S) hS)⁻¹) *
        MetricScaling.intrinsicEDist (riemannianMetric p m S hS) x y := by
  exact MetricScaling.intrinsicEDist_rescale_sq (riemannianMetric p m S hS)
    (inv_pos.mpr (compactDiameter_pos (p := p) (m := m) (S := S) hS)) x y

theorem normalizedRiemannianMetric_isRiemannian (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
      ⟨(normalizedRiemannianMetric p m S hS).toRiemannianMetric⟩
    letI : PseudoEMetricSpace (Manifold p m) :=
      (normalizedMetricSpace p m S hS).toPseudoEMetricSpace
    IsRiemannianManifold (model p m) (Manifold p m) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  exact MetricScaling.dividedMetric_isRiemannian (riemannianMetric p m S hS)
    (pathMetricSpace_isRiemannian p m S hS) (compactDiameter_pos (p := p) (m := m) hS)

theorem normalizedRiemannianMetric_sectional_nonneg {S : ℝ} {p m : ℕ} (hS : 0 < S)
    (q : Manifold p m) (u v : TangentSpace (model p m) q) :
    0 ≤ Geometry.metricSectionalCurvature (normalizedRiemannianMetric p m S hS) q u v := by
  let c : ℝ := ((compactDiameter (p := p) (m := m) hS)⁻¹)^2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr (compactDiameter_pos (p := p) (m := m) hS))
  have he : Geometry.metricSectionalCurvature (normalizedRiemannianMetric p m S hS) q u v =
      c⁻¹*Geometry.metricSectionalCurvature (riemannianMetric p m S hS) q u v := by
    simpa only [normalizedRiemannianMetric, MetricScaling.rescale, Geometry.metricSectionalCurvature]
      using (riemannianMetric p m S hS).sectionalCurvature_leviCivitaConnection_rescale_const hc q u v
  rw [he]
  exact mul_nonneg (inv_nonneg.mpr hc.le) (riemannianMetric_sectional_nonneg hS q u v)

end
end RicciVerification.Comparison
