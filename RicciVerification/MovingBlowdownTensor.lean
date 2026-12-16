module

public import RicciVerification.MovingBlowdownMetric

/-! Exact actual moving pullback tensor in the paper's coordinates.
The affine chart and Frechet differential are genuine. The original
contact term is retained with its exact moving coupling, rather than
replaced by the limiting Euclidean form before taking a limit. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def movingA (r R u : ℝ) : ℝ := paperA (r+R*u)/paperA r
 def movingB (r R u : ℝ) : ℝ := paperB (r+R*u)/paperB r
 def movingCoupling (r R : ℝ) : ℝ := R*paperB r/(paperA r)^2

 theorem movingLinear_theta {m : ℕ} (r R : ℝ) (q v : Reduced.Space m) :
    heisTheta (movingChart m r R q).2 (movingLinear m r R v).2=
      (R/paperB r)*(v.2.2.2-movingCoupling r R*∑i,q.2.1 i*v.2.2.1 i) := by
  simp only [movingChart_apply,movingLinear_apply,heisTheta,Pi.smul_apply,smul_eq_mul]
  have hs : (∑i,(R/paperA r*q.2.1 i)*(R/paperA r*v.2.2.1 i))=
      (R/paperA r)^2*∑i,q.2.1 i*v.2.2.1 i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  unfold movingCoupling
  field_simp [(paperA_pos r).ne',(paperB_pos r).ne'] <;> ring

 theorem movingTensor_apply {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) (q v w : Reduced.Space m) :
    movingTensor m r R q v w=Reduced.radial v*Reduced.radial w+
      movingA r R (Reduced.radial q)^2*((∑i,v.2.1 i*w.2.1 i)+∑i,v.2.2.1 i*w.2.2.1 i)+
      movingB r R (Reduced.radial q)^2*
        ((v.2.2.2-movingCoupling r R*∑i,q.2.1 i*v.2.2.1 i)*
          (w.2.2.2-movingCoupling r R*∑i,q.2.1 i*w.2.2.1 i)) := by
  change R⁻¹^2*Cartesian.metricTensor (movingChart m r R q) (movingLinear m r R v) (movingLinear m r R w)=_
  rw [Reduced.metricTensor_apply,movingChart_radial,movingLinear_radial,movingLinear_radial,
    movingLinear_theta,movingLinear_theta]
  simp only [movingLinear_apply,Pi.smul_apply,smul_eq_mul]
  have hs (x y : Fin m → ℝ) : (∑i,(R/paperA r*x i)*(R/paperA r*y i))=
      (R/paperA r)^2*∑i,x i*y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,hs]
  unfold movingA movingB
  field_simp [hR,(paperA_pos r).ne',(paperB_pos r).ne'] <;> ring

#print axioms movingLinear_theta
#print axioms movingTensor_apply
end
end RicciVerification.Blowdown
