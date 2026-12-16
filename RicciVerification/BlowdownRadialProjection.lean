module

public import RicciVerification.Completeness
public import RicciVerification.ReducedMetric
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Smooth genuine radial projections used to remove the source sphere
factor without ignoring ambient paths. The radius is sqrt(epsilon+|u|²),
so every epsilon>0 is smooth at the polar axis. The full actual metric
quadratic form decreases, including horizontal and Heisenberg central
terms. This supplies a real derivative bound; no quotient-distance or
pointed limit theorem is assumed. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def polarEnergy {p m : ℕ} (q v : Cartesian.Space p m) : ℝ :=
    Cartesian.sphericalWeight q*(∑ i,(v.1 i)^2)+
      Cartesian.axisCorrection q*(Cartesian.radialCovector q v)^2
 def regularizedMap {p m : ℕ} (ε : ℝ) (q : Cartesian.Space p m) : Reduced.Space m :=
    ((fun _ => Cartesian.smoothRadius ε q),q.2)
 def regularizedDerivative {p m : ℕ} (ε : ℝ) (q : Cartesian.Space p m) :
    Cartesian.Space p m →L[ℝ] Reduced.Space m :=
    (ContinuousLinearMap.pi (fun _ : Fin (0+1) =>
      (Cartesian.smoothRadius ε q)⁻¹ • Cartesian.radialCovector q)).prod
        (ContinuousLinearMap.snd ℝ _ _)

 @[simp] theorem regularizedDerivative_apply {p m : ℕ} (ε : ℝ) (q v : Cartesian.Space p m) :
    regularizedDerivative ε q v=
      ((fun _ => (Cartesian.smoothRadius ε q)⁻¹*Cartesian.radialCovector q v),v.2) := rfl

 theorem regularizedMap_hasFDerivAt {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (q : Cartesian.Space p m) :
    HasFDerivAt (@regularizedMap p m ε) (regularizedDerivative ε q) q := by
  exact (hasFDerivAt_pi.mpr (fun _ : Fin (0+1) => Cartesian.smoothRadius_hasFDerivAt hε q)).prodMk
    hasFDerivAt_snd

 theorem regularizedMap_contDiff {p m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (@regularizedMap p m ε) :=
    (contDiff_pi.mpr (fun _ : Fin (0+1) => Cartesian.smoothRadius_contDiff hε)).prodMk contDiff_snd

 theorem polarEnergy_nonneg {p m : ℕ} (q v : Cartesian.Space p m) : 0 ≤ polarEnergy q v := by
  exact add_nonneg (mul_nonneg (Cartesian.sphericalWeight_pos q).le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (Cartesian.axisCorrection_pos q).le (sq_nonneg _))

 theorem radialCovector_sq_le_polar {p m : ℕ} (q v : Cartesian.Space p m) :
    (Cartesian.radialCovector q v)^2≤Cartesian.radiusSquared q*polarEnergy q v := by
  have hcs : (Cartesian.radialCovector q v)^2≤Cartesian.radiusSquared q*(∑ i,(v.1 i)^2) := by
    simpa [Cartesian.radialCovector,Cartesian.radiusSquared] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q.1 v.1
  have hm := mul_le_mul_of_nonneg_left hcs (Cartesian.sphericalWeight_pos q).le
  calc
    _ = (Cartesian.sphericalWeight q+Cartesian.radiusSquared q*Cartesian.axisCorrection q)*
        (Cartesian.radialCovector q v)^2 := by rw [Cartesian.polar_weights_identity];ring
    _ ≤ Cartesian.sphericalWeight q*(Cartesian.radiusSquared q*(∑ i,(v.1 i)^2))+
        Cartesian.radiusSquared q*Cartesian.axisCorrection q*(Cartesian.radialCovector q v)^2 := by nlinarith
    _ = _ := by unfold polarEnergy;ring

 theorem regularized_radial_energy {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (q v : Cartesian.Space p m) :
    ((Cartesian.smoothRadius ε q)⁻¹*Cartesian.radialCovector q v)^2≤polarEnergy q v := by
  have hs := Cartesian.radiusSquared_nonneg q
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ ε+Cartesian.radiusSquared q)
  have hr : 0 < Cartesian.smoothRadius ε q := Real.sqrt_pos.mpr (by linarith)
  rw [mul_pow,inv_pow,inv_mul_eq_div]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  unfold Cartesian.smoothRadius
  rw [hsq]
  nlinarith [radialCovector_sq_le_polar q v,mul_nonneg hε.le (polarEnergy_nonneg q v)]

 /-- Every smooth regularized projection decreases the actual tensor. -/
 theorem regularizedMap_metric_le {p m : ℕ} {ε : ℝ} (hε : 0 < ε) (q v : Cartesian.Space p m) :
    Cartesian.metricTensor (regularizedMap ε q) (regularizedDerivative ε q v) (regularizedDerivative ε q v)≤
      Cartesian.metricTensor q v v := by
  let r := Cartesian.smoothRadius ε q
  have hs := Cartesian.radiusSquared_nonneg q
  have hsq : r^2=ε+Cartesian.radiusSquared q := Real.sq_sqrt (by linarith)
  have hreg : Cartesian.radiusSquared q≤r^2 := by linarith
  have hA := Cartesian.horizontalWeight_lower_on_region q r hreg
  have hB := Cartesian.centralWeight_lower_on_region q r hreg
  have hA2 := pow_le_pow_left₀ (paperA_pos r).le hA 2
  have hB2 := pow_le_pow_left₀ (paperB_pos r).le hB 2
  have hhor : 0≤(∑ i,(v.2.1 i)^2)+∑ i,(v.2.2.1 i)^2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hH := mul_le_mul_of_nonneg_right hA2 hhor
  have hC := mul_le_mul_of_nonneg_right hB2 (sq_nonneg (heisTheta q.2 v.2))
  have hR := regularized_radial_energy hε q v
  have hfull : Cartesian.metricTensor q v v=polarEnergy q v+
      Cartesian.horizontalWeight q^2*((∑ i,(v.2.1 i)^2)+∑ i,(v.2.2.1 i)^2)+
      Cartesian.centralWeight q^2*(heisTheta q.2 v.2)^2 := by
    rw [Cartesian.metricTensor_self_squares]
    simp [polarEnergy,Cartesian.radialCovector,heisTheta]
  rw [Reduced.metricTensor_apply,regularizedDerivative_apply]
  change ((Cartesian.smoothRadius ε q)⁻¹*Cartesian.radialCovector q v)*
      ((Cartesian.smoothRadius ε q)⁻¹*Cartesian.radialCovector q v)+
      paperA r^2*((∑ i,v.2.1 i*v.2.1 i)+∑ i,v.2.2.1 i*v.2.2.1 i)+
      paperB r^2*(heisTheta q.2 v.2*heisTheta q.2 v.2)≤Cartesian.metricTensor q v v
  simp only [←pow_two]
  rw [hfull]
  nlinarith only [hR,hH,hC]

#print axioms regularizedMap_hasFDerivAt
#print axioms radialCovector_sq_le_polar
#print axioms regularizedMap_metric_le

end
end RicciVerification.Blowdown
