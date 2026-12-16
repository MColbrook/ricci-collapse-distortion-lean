module

public import RicciVerification.CompactVolumeComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Genuine total-volume collapse of the diameter-normalized source
Riemannian metrics. The bound is weaker than the paper's auxiliary sharp
volume estimate, and proves its asserted normalized-volume limit. -/
@[expose] public section
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem normalizedRiemannianMetric_volume_le_sqrt {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) :
    Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) ≤
      volumeComparisonConstant p m/Real.sqrt S := by
  have hs : 0 < S := by linarith
  have hr : 1 ≤ Real.sqrt S := by
    nlinarith [Real.sq_sqrt hs.le,Real.sqrt_nonneg S]
  have hp : Real.sqrt S ≤ (Real.sqrt S)^(2*m+1) := by
    rw [pow_succ]
    have hb : 1 ≤ (Real.sqrt S)^(2*m) := one_le_pow₀ hr
    nlinarith [mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg S)]
  exact (normalizedRiemannianMetric_volume_upper hS).trans
    (div_le_div_of_nonneg_left (volumeComparisonConstant_nonneg p m) (Real.sqrt_pos.mpr hs) hp)

/-- Actual total Riemannian volume; values at S<=0 only make the parameter
function total and do not enter any geometric limit claim. -/
 def normalizedTotalVolume (p m : ℕ) (S : ℝ) : ℝ :=
  if hS : 0 < S then Geometry.metricVolume (normalizedRiemannianMetric p m S hS) else 0

 theorem normalizedTotalVolume_nonneg (p m : ℕ) (S : ℝ) :
    0 ≤ normalizedTotalVolume p m S := by
  unfold normalizedTotalVolume
  split_ifs
  · exact Geometry.metricVolume_nonneg _
  · exact le_rfl

 theorem normalizedTotalVolume_le {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) :
    normalizedTotalVolume p m S ≤ volumeComparisonConstant p m/Real.sqrt S := by
  have hs : 0 < S := by linarith
  simpa only [normalizedTotalVolume, dif_pos hs] using
    normalizedRiemannianMetric_volume_le_sqrt (p := p) (m := m) hS

/-- The asserted normalized volume tends to zero for the actual metrics,
with all dimensions retained and no assumed geometric limit. -/
 theorem normalizedTotalVolume_tendsto (p m : ℕ) :
    Filter.Tendsto (normalizedTotalVolume p m) Filter.atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C := volumeComparisonConstant p m
  have hC : 0 ≤ C := volumeComparisonConstant_nonneg p m
  refine ⟨max 1 ((2*C/ε)^2), ?_⟩
  intro S hS
  have hs1 : 1 ≤ S := (le_max_left _ _).trans hS
  have hs : 0 < S := by linarith
  have hsq : (2*C/ε)^2 ≤ S := (le_max_right _ _).trans hS
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*C/ε)] at hroot
  have hb : C/Real.sqrt S < ε := by
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr hs)).mpr
    have hm := mul_le_mul_of_nonneg_left hroot hε.le
    have he : ε*(2*C/ε) = 2*C := by field_simp
    rw [he] at hm
    rcases eq_or_lt_of_le hC with hzero | hpos
    · have hcz : C = 0 := hzero.symm
      rw [hcz]
      exact mul_pos hε (Real.sqrt_pos.mpr hs)
    · linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (normalizedTotalVolume_nonneg p m S)]
  exact (normalizedTotalVolume_le hs1).trans_lt hb

#print axioms normalizedRiemannianMetric_volume_le_sqrt
#print axioms normalizedTotalVolume_nonneg
#print axioms normalizedTotalVolume_tendsto

end
end RicciVerification.Compact
