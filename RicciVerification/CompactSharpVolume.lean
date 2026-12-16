module

public import RicciVerification.CompactHopfDensityBound
public import RicciVerification.ComparisonPoleVolumeMeasure
public import RicciVerification.CompactVolumeLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact auxiliary volume exponents from the supplied paper. Constants
are chosen before the scale. The actual compact tensor, pole metric,
round Hopf metric and diameter normalization are retained throughout. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 def sharpVolumeConstant (p m : ℕ) : ℝ :=
  Real.pi * Geometry.metricVolume (Cartesian.roundMetric p) * Geometry.metricVolume (Comparison.roundMetric m)

 theorem sharpVolumeConstant_nonneg (p m : ℕ) : 0≤sharpVolumeConstant p m :=
  mul_nonneg (mul_nonneg Real.pi_pos.le (Geometry.metricVolume_nonneg _)) (Geometry.metricVolume_nonneg _)

 theorem kappa_eq_inv_sqrt {S : ℝ} (hS : 0<S) : κ S=(Real.sqrt S)⁻¹ := by
  rw [κ,neg_div,Real.rpow_neg hS.le,← Real.sqrt_eq_rpow]

 theorem compact_volume_sharp_sqrt {p m : ℕ} {S : ℝ} (hS : 1≤S) :
    Geometry.metricVolume (riemannianMetric p m S (by linarith)) ≤
      sharpVolumeConstant p m*S*(Real.sqrt S)^(p+m+1) := by
  have hs : 0<S := by linarith
  have hv := Geometry.metricVolume_nonneg (Comparison.roundMetric m)
  have h := compact_volume_le_comparison (p := p) (m := m) hS
  rw [Comparison.riemannianMetric,Geometry.metricVolume_prod] at h
  have hbound := mul_le_mul_of_nonneg_right (Comparison.pole_volume_bound hs p) hv
  have hkpos := κ_pos hs
  have hscaled := mul_le_mul_of_nonneg_left hbound
    (show 0≤1/(κ S)^(m+1) by positivity)
  refine h.trans (hscaled.trans_eq ?_)
  have hk : 1/(κ S)^(m+1)=(Real.sqrt S)^(m+1) := by
    rw [kappa_eq_inv_sqrt hs,inv_pow,one_div,inv_inv]
  rw [hk,show p+m+1=p+(m+1) by omega,pow_add,sharpVolumeConstant]
  ring

 theorem sqrt_power_eq_rpow {S : ℝ} (hS : 0<S) (k : ℕ) :
    (Real.sqrt S)^k = S^((k : ℝ)/2) := by
  rw [← Real.rpow_natCast,Real.sqrt_eq_rpow,← Real.rpow_mul hS.le]
  congr 1
  ring

 theorem compact_volume_sharp {p m : ℕ} {S : ℝ} (hS : 1≤S) :
    Geometry.metricVolume (riemannianMetric p m S (by linarith)) ≤
      sharpVolumeConstant p m * S^(((p : ℝ)+m+3)/2) := by
  have hs : 0<S := by linarith
  have he : S*(Real.sqrt S)^(p+m+1)=S^(((p : ℝ)+m+3)/2) := by
    calc
      _ = S*S^(((p+m+1 : ℕ) : ℝ)/2) := by rw [sqrt_power_eq_rpow hs]
      _ = S^((1 : ℝ))*S^(((p+m+1 : ℕ) : ℝ)/2) := by rw [Real.rpow_one]
      _ = S^((1 : ℝ)+((p+m+1 : ℕ) : ℝ)/2) := (Real.rpow_add hs _ _).symm
      _ = S^(((p : ℝ)+m+3)/2) := by congr 1; push_cast; ring
  simpa only [mul_assoc,he] using compact_volume_sharp_sqrt (p := p) (m := m) hS

 theorem normalized_sharp_factor {S D C : ℝ} (hS : 0<S) (hD : 0<D)
    (hC : 0≤C) (hdiam : Real.pi*S≤D) (p m : ℕ) :
    (D⁻¹)^(p+2*m+2)*(C*S*(Real.sqrt S)^(p+m+1)) ≤
      (C/Real.pi^(p+2*m+2))/(Real.sqrt S)^(p+3*m+1) := by
  have hr := Real.sqrt_pos.mpr hS
  have hroot := Real.sq_sqrt hS.le
  have hi : D⁻¹≤(Real.pi*S)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (mul_pos Real.pi_pos hS) hdiam
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr hD.le) hi (p+2*m+2)
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
  have hn : (Real.pi*S)^(p+2*m+2) =
      Real.pi^(p+2*m+2)*((Real.sqrt S)^(p+m+3)*(Real.sqrt S)^(p+3*m+1)) := by
    calc
      _ = Real.pi^(p+2*m+2)*S^(p+2*m+2) := by rw [mul_pow]
      _ = Real.pi^(p+2*m+2)*((Real.sqrt S)^2)^(p+2*m+2) := by rw [hroot]
      _ = Real.pi^(p+2*m+2)*(Real.sqrt S)^(2*(p+2*m+2)) := by rw [pow_mul]
      _ = _ := by rw [← pow_add]; congr 2; omega
  have hnum : S*(Real.sqrt S)^(p+m+1)=(Real.sqrt S)^(p+m+3) := by
    calc
      _ = (Real.sqrt S)^2*(Real.sqrt S)^(p+m+1) := by rw [hroot]
      _ = (Real.sqrt S)^(2+(p+m+1)) := (pow_add _ _ _).symm
      _ = _ := by congr 1; omega
  rw [inv_pow]
  calc
    _ = (C*(S*(Real.sqrt S)^(p+m+1)))/((Real.pi*S)^(p+2*m+2)) := by ring
    _ = (C*(Real.sqrt S)^(p+m+3))/
        (Real.pi^(p+2*m+2)*((Real.sqrt S)^(p+m+3)*(Real.sqrt S)^(p+3*m+1))) := by rw [hnum,hn]
    _ = (C/Real.pi^(p+2*m+2))/(Real.sqrt S)^(p+3*m+1) := by
      field_simp [hr.ne',Real.pi_pos.ne'] <;> ring

 def sharpNormalizedVolumeConstant (p m : ℕ) : ℝ :=
  sharpVolumeConstant p m/Real.pi^(p+2*m+2)

 theorem sharpNormalizedVolumeConstant_nonneg (p m : ℕ) : 0≤sharpNormalizedVolumeConstant p m :=
  div_nonneg (sharpVolumeConstant_nonneg p m) (pow_nonneg Real.pi_pos.le _)

 theorem normalized_volume_sharp_sqrt {p m : ℕ} {S : ℝ} (hS : 1≤S) :
    Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) ≤
      sharpNormalizedVolumeConstant p m/(Real.sqrt S)^(p+3*m+1) := by
  have hs : 0<S := by linarith
  have hD := compactDiameter_pos (p := p) (m := m) hs
  rw [normalizedRiemannianMetric_volume_eq_scaled hs]
  refine (mul_le_mul_of_nonneg_left (compact_volume_sharp_sqrt hS)
    (pow_nonneg (inv_nonneg.mpr hD.le) (p+2*m+2))).trans ?_
  exact normalized_sharp_factor hs (compactDiameter_pos hs) (sharpVolumeConstant_nonneg p m)
    (compactDiameter_lower hs) p m

 theorem normalized_volume_sharp {p m : ℕ} {S : ℝ} (hS : 1≤S) :
    Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) ≤
      sharpNormalizedVolumeConstant p m * S^(-((p : ℝ)+3*m+1)/2) := by
  have hs : 0<S := by linarith
  have he : sharpNormalizedVolumeConstant p m/(Real.sqrt S)^(p+3*m+1) =
      sharpNormalizedVolumeConstant p m * S^(-((p : ℝ)+3*m+1)/2) := by
    rw [sqrt_power_eq_rpow hs,div_eq_mul_inv,← Real.rpow_neg hs.le]
    congr 1
    push_cast
    ring
  rw [← he]
  exact normalized_volume_sharp_sqrt hS

 theorem normalized_volume_sharp_uniform (p m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀(S : ℝ)(hS : 1≤S),
      Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) ≤
        C*S^(-((p : ℝ)+3*m+1)/2) := by
  refine ⟨1+sharpNormalizedVolumeConstant p m,by linarith [sharpNormalizedVolumeConstant_nonneg p m],?_⟩
  intro S hS
  exact (normalized_volume_sharp hS).trans
    (mul_le_mul_of_nonneg_right (by linarith : sharpNormalizedVolumeConstant p m≤1+sharpNormalizedVolumeConstant p m)
      (Real.rpow_nonneg (by linarith : (0 : ℝ)≤S) _))

end
end RicciVerification.Compact

#print axioms RicciVerification.Compact.sharpVolumeConstant
#print axioms RicciVerification.Compact.sharpVolumeConstant_nonneg
#print axioms RicciVerification.Compact.kappa_eq_inv_sqrt
#print axioms RicciVerification.Compact.compact_volume_sharp_sqrt
#print axioms RicciVerification.Compact.sqrt_power_eq_rpow
#print axioms RicciVerification.Compact.compact_volume_sharp
#print axioms RicciVerification.Compact.normalized_sharp_factor
#print axioms RicciVerification.Compact.sharpNormalizedVolumeConstant
#print axioms RicciVerification.Compact.sharpNormalizedVolumeConstant_nonneg
#print axioms RicciVerification.Compact.normalized_volume_sharp_sqrt
#print axioms RicciVerification.Compact.normalized_volume_sharp
#print axioms RicciVerification.Compact.normalized_volume_sharp_uniform
