module

public import RicciVerification.CompactGlobalUpperBound
public import RicciVerification.CompactNormalizedMetric
public import RicciVerification.MetricProductVolume
public import RicciVerification.MetricVolumeHomothety
public import RicciVerification.MetricVolumeScalars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuine product-metric upper comparison for the volume of the
actual diameter-normalized source metrics. The shrinking Hopf factor
supplies volume decay; no volume conclusion is an assumption. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 def volumePoleRoundMetric (p : ℕ) :
    ContMDiffRiemannianMetric (𝓡 (p+1)) ∞ (EuclideanSpace ℝ (Fin (p+1)))
      (TangentSpace (𝓡 (p+1)) : PoleSphere p → Type _) :=
    (TauCeti.sphereRoundMetric (E := PoleAmbient p) (n := p+1)).ofLE le_top

 def volumeHopfRoundMetric (m : ℕ) :
    ContMDiffRiemannianMetric (𝓡 (2*m+1)) ∞ (EuclideanSpace ℝ (Fin (2*m+1)))
      (TangentSpace (𝓡 (2*m+1)) : HopfSphere m → Type _) :=
    (TauCeti.sphereRoundMetric (E := HopfAmbient m) (n := 2*m+1)).ofLE le_top

 theorem volumePoleRoundMetric_inner {p : ℕ} (q : PoleSphere p)
    (u v : TangentSpace (𝓡 (p+1)) q) :
    (volumePoleRoundMetric p).inner q u v =
      inner ℝ (mvfderiv (𝓡 (p+1)) (Subtype.val : PoleSphere p → PoleAmbient p) q u)
        (mvfderiv (𝓡 (p+1)) (Subtype.val : PoleSphere p → PoleAmbient p) q v) := by
  rw [volumePoleRoundMetric, ContMDiffRiemannianMetric.ofLE_inner]
  exact TauCeti.sphereRoundMetric_inner q u v

 theorem volumeHopfRoundMetric_inner {m : ℕ} (q : HopfSphere m)
    (u v : TangentSpace (𝓡 (2*m+1)) q) :
    (volumeHopfRoundMetric m).inner q u v =
      inner ℝ (mvfderiv (𝓡 (2*m+1)) (Subtype.val : HopfSphere m → HopfAmbient m) q u)
        (mvfderiv (𝓡 (2*m+1)) (Subtype.val : HopfSphere m → HopfAmbient m) q v) := by
  rw [volumeHopfRoundMetric, ContMDiffRiemannianMetric.ofLE_inner]
  exact TauCeti.sphereRoundMetric_inner q u v

 def volumeUpperNormalizedMetric (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (model p m) ∞
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (TangentSpace (model p m) : Manifold p m → Type _) :=
    (MetricScaling.rescale (volumePoleRoundMetric p) ((Real.pi⁻¹)^2)
      (sq_pos_of_pos (inv_pos.mpr Real.pi_pos))).prodTangentSpace
    (MetricScaling.rescale (volumeHopfRoundMetric m) (((Real.pi*Real.sqrt S)⁻¹)^2)
      (sq_pos_of_pos (inv_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hS)))))

 theorem volumeUpperNormalizedMetric_inner {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (u v : TangentSpace (model p m) q) :
    (volumeUpperNormalizedMetric p m S hS).inner q u v =
      (Real.pi⁻¹)^2 * inner ℝ (mvfderiv (model p m) inclusion q u).1
        (mvfderiv (model p m) inclusion q v).1 +
      ((Real.pi*Real.sqrt S)⁻¹)^2 * inner ℝ (mvfderiv (model p m) inclusion q u).2
        (mvfderiv (model p m) inclusion q v).2 := by
  rw [volumeUpperNormalizedMetric, ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply, MetricScaling.rescale_inner,
    volumePoleRoundMetric_inner, volumeHopfRoundMetric_inner, inclusion_mvfderiv]

 theorem normalized_volume_coefficients {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    let D := compactDiameter (p := p) (m := m) hS
    (D⁻¹)^2*S^2 ≤ (Real.pi⁻¹)^2 ∧
      (D⁻¹)^2*S ≤ ((Real.pi*Real.sqrt S)⁻¹)^2 := by
  exact Geometry.normalized_volume_factors hS
    (compactDiameter_pos (p := p) (m := m) hS)
    (compactDiameter_lower (p := p) (m := m) hS)

 theorem normalizedRiemannianMetric_le_volumeUpper {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (u : TangentSpace (model p m) q) :
    (normalizedRiemannianMetric p m S (by linarith)).inner q u u ≤
      (volumeUpperNormalizedMetric p m S (by linarith)).inner q u u := by
  have hs : 0 < S := by linarith
  obtain ⟨hP,hH⟩ := normalized_volume_coefficients (p := p) (m := m) hs
  have hp0 : 0 ≤ inner ℝ (mvfderiv (model p m) inclusion q u).1
      (mvfderiv (model p m) inclusion q u).1 := real_inner_self_nonneg
  have hh0 : 0 ≤ inner ℝ (mvfderiv (model p m) inclusion q u).2
      (mvfderiv (model p m) inclusion q u).2 := real_inner_self_nonneg
  have hbound := mul_le_mul_of_nonneg_left (riemannianMetric_le_roundProduct hS q u)
    (sq_nonneg ((compactDiameter (p := p) (m := m) hs)⁻¹))
  rw [normalizedRiemannianMetric_inner, volumeUpperNormalizedMetric_inner]
  have hpp := mul_le_mul_of_nonneg_right hP hp0
  have hhh := mul_le_mul_of_nonneg_right hH hh0
  nlinarith only [hbound,hpp,hhh]

 def volumeComparisonConstant (p m : ℕ) : ℝ :=
    (Real.pi⁻¹)^(p+1)*Geometry.metricVolume (volumePoleRoundMetric p) *
      (Real.pi⁻¹)^(2*m+1)*Geometry.metricVolume (volumeHopfRoundMetric m)

 theorem volumeComparisonConstant_nonneg (p m : ℕ) : 0 ≤ volumeComparisonConstant p m := by
  unfold volumeComparisonConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr Real.pi_pos.le) _)
    (Geometry.metricVolume_nonneg _)) (pow_nonneg (inv_nonneg.mpr Real.pi_pos.le) _))
    (Geometry.metricVolume_nonneg _)

 theorem volumeUpperNormalizedMetric_volume {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    Geometry.metricVolume (volumeUpperNormalizedMetric p m S hS) =
      volumeComparisonConstant p m/(Real.sqrt S)^(2*m+1) := by
  rw [volumeUpperNormalizedMetric, Geometry.metricVolume_prod,
    Geometry.metricVolume_rescale_sq _ (inv_pos.mpr Real.pi_pos),
    Geometry.metricVolume_rescale_sq _ (inv_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hS)))]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  unfold volumeComparisonConstant
  rw [mul_inv_rev, mul_pow]
  ring

 theorem normalizedRiemannianMetric_volume_upper {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) :
    Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) ≤
      volumeComparisonConstant p m/(Real.sqrt S)^(2*m+1) := by
  have hs : 0 < S := by linarith
  have h := Geometry.metricVolume_le_of_inner_le (volumeUpperNormalizedMetric p m S hs)
    (normalizedRiemannianMetric p m S hs) (by norm_num : (0 : ℝ) ≤ 1)
    (fun q u => by simpa only [one_pow,one_mul] using normalizedRiemannianMetric_le_volumeUpper hS q u)
  simpa only [one_pow,one_mul,volumeUpperNormalizedMetric_volume hs] using h

#print axioms normalizedRiemannianMetric_le_volumeUpper
#print axioms volumeUpperNormalizedMetric_volume
#print axioms normalizedRiemannianMetric_volume_upper

end
end RicciVerification.Compact
