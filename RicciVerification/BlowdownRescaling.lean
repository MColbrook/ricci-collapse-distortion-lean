module

public import RicciVerification.BlowdownCoefficients
public import RicciVerification.ReducedMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Genuine linear coordinate rescaling of the original radial--Heisenberg
metric. The displayed source blowdown line element is derived from the
actual Cartesian tensor and actual Frechet derivative. No Ricci, distance
convergence, completion or embedding conclusion is assumed here. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 /-- Inverse of the source coordinates u=r/R, X=a(R)x/R,
 Y=a(R)y/R, Z=b(R)z/R. -/
 def rescaling (m : ℕ) (R : ℝ) : Reduced.Space m →L[ℝ] Reduced.Space m :=
    (R • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).prodMap
      (((R/paperA R) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
        (((R/paperA R) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
          ((R/paperB R) • ContinuousLinearMap.id ℝ ℝ)))

 @[simp] theorem rescaling_apply {m : ℕ} (R : ℝ) (q : Reduced.Space m) :
    rescaling m R q=(R • q.1,(R/paperA R) • q.2.1,
      (R/paperA R) • q.2.2.1,(R/paperB R)*q.2.2.2) := rfl

 theorem rescaling_hasFDerivAt {m : ℕ} (R : ℝ) (q : Reduced.Space m) :
    HasFDerivAt (rescaling m R) (rescaling m R) q := (rescaling m R).hasFDerivAt

 theorem rescaling_contDiff (m : ℕ) (R : ℝ) : ContDiff ℝ ∞ (rescaling m R) :=
    (rescaling m R).contDiff

 @[simp] theorem rescaling_radial {m : ℕ} (R : ℝ) (q : Reduced.Space m) :
    Reduced.radial (rescaling m R q)=R*Reduced.radial q := rfl

 theorem rescaling_theta {m : ℕ} (R : ℝ) (q v : Reduced.Space m) :
    heisTheta (rescaling m R q).2 (rescaling m R v).2 =
      (R/paperB R)*(v.2.2.2-coupling R*∑ i,q.2.1 i*v.2.2.1 i) := by
  have hA := (paperA_pos R).ne'
  have hB := (paperB_pos R).ne'
  simp only [rescaling_apply,heisTheta,Pi.smul_apply,smul_eq_mul]
  have hs : (∑ i,(R/paperA R*q.2.1 i)*(R/paperA R*v.2.2.1 i)) =
      (R/paperA R)^2*∑ i,q.2.1 i*v.2.2.1 i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  unfold coupling
  field_simp
  <;> ring

 /-- The actual R^{-2} rescaled tensor is exactly equation (6.1),
 including its original contact coupling. -/
 theorem rescaling_metricTensor {m : ℕ} {R : ℝ} (hR : R ≠ 0)
    (q v w : Reduced.Space m) :
    R⁻¹^2*Cartesian.metricTensor (rescaling m R q) (rescaling m R v) (rescaling m R w) =
      Reduced.radial v*Reduced.radial w+
        horizontalRatio R (Reduced.radial q)^2*
          ((∑ i,v.2.1 i*w.2.1 i)+∑ i,v.2.2.1 i*w.2.2.1 i)+
        centralRatio R (Reduced.radial q)^2*
          ((v.2.2.2-coupling R*∑ i,q.2.1 i*v.2.2.1 i)*
            (w.2.2.2-coupling R*∑ i,q.2.1 i*w.2.2.1 i)) := by
  have hA := (paperA_pos R).ne'
  have hB := (paperB_pos R).ne'
  rw [Reduced.metricTensor_apply,rescaling_radial,rescaling_radial,rescaling_radial,
    rescaling_theta,rescaling_theta]
  simp only [rescaling_apply,Pi.smul_apply,smul_eq_mul]
  have hs (x y : Fin m → ℝ) :
      (∑ i,(R/paperA R*x i)*(R/paperA R*y i))=(R/paperA R)^2*∑ i,x i*y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,hs]
  unfold horizontalRatio centralRatio
  field_simp
  <;> ring

#print axioms rescaling_hasFDerivAt
#print axioms rescaling_theta
#print axioms rescaling_metricTensor

end
end RicciVerification.Blowdown
