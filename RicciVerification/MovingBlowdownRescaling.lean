module

public import RicciVerification.BlowdownRescalingEquiv
public import RicciVerification.RadialMotion
public import RicciVerification.MovingBlowdownCoefficients

/-! Genuine affine coordinates centered at a moving radial basepoint.
The map is a global smooth diffeomorphism of the signed radial--Heisenberg
Cartesian model for every nonzero distance scale. Its linear differential
is explicit and uses the paper warps at the actual center radius. -/
@[expose] public section
open Bundle Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def movingLinear (m : ℕ) (r R : ℝ) : Reduced.Space m →L[ℝ] Reduced.Space m :=
    (R • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).prodMap
      (((R/paperA r) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
        (((R/paperA r) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
          ((R/paperB r) • ContinuousLinearMap.id ℝ ℝ)))

 def movingInverseLinear (m : ℕ) (r R : ℝ) : Reduced.Space m →L[ℝ] Reduced.Space m :=
    (R⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).prodMap
      (((paperA r/R) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
        (((paperA r/R) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
          ((paperB r/R) • ContinuousLinearMap.id ℝ ℝ)))

 theorem movingLinear_apply {m : ℕ} (r R : ℝ) (q : Reduced.Space m) :
    movingLinear m r R q=(R • q.1,(R/paperA r) • q.2.1,(R/paperA r) • q.2.2.1,(R/paperB r)*q.2.2.2) := rfl

 theorem movingInverseLinear_apply {m : ℕ} (r R : ℝ) (q : Reduced.Space m) :
    movingInverseLinear m r R q=(R⁻¹ • q.1,(paperA r/R) • q.2.1,(paperA r/R) • q.2.2.1,(paperB r/R)*q.2.2.2) := rfl

 theorem movingLinear_left {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) :
    Function.LeftInverse (movingInverseLinear m r R) (movingLinear m r R) := by
  intro q
  ext i <;> simp [movingLinear_apply,movingInverseLinear_apply,Pi.smul_apply,smul_eq_mul,hR,
    (paperA_pos r).ne',(paperB_pos r).ne'] <;> field_simp [hR,(paperA_pos r).ne',(paperB_pos r).ne']

 theorem movingLinear_right {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) :
    Function.RightInverse (movingInverseLinear m r R) (movingLinear m r R) := by
  intro q
  ext i <;> simp [movingLinear_apply,movingInverseLinear_apply,Pi.smul_apply,smul_eq_mul,hR,
    (paperA_pos r).ne',(paperB_pos r).ne'] <;> field_simp [hR,(paperA_pos r).ne',(paperB_pos r).ne']

 def movingOffset (m : ℕ) (r : ℝ) : Reduced.Space m := radialRay (0 : HeisenbergCoordinates m) r
 def movingChart (m : ℕ) (r R : ℝ) (q : Reduced.Space m) : Reduced.Space m := movingOffset m r+movingLinear m r R q
 def movingInverseChart (m : ℕ) (r R : ℝ) (q : Reduced.Space m) : Reduced.Space m :=
    movingInverseLinear m r R (q-movingOffset m r)

 theorem movingChart_apply {m : ℕ} (r R : ℝ) (q : Reduced.Space m) :
    movingChart m r R q=((fun i => r+R*q.1 i),(R/paperA r) • q.2.1,
      (R/paperA r) • q.2.2.1,(R/paperB r)*q.2.2.2) := by
  ext i <;> simp [movingChart,movingOffset,movingLinear_apply,radialRay,Pi.smul_apply,smul_eq_mul]

 theorem movingChart_radial {m : ℕ} (r R : ℝ) (q : Reduced.Space m) :
    Reduced.radial (movingChart m r R q)=r+R*Reduced.radial q := rfl

 theorem movingLinear_radial {m : ℕ} (r R : ℝ) (v : Reduced.Space m) :
    Reduced.radial (movingLinear m r R v)=R*Reduced.radial v := rfl

 theorem movingChart_hasFDerivAt {m : ℕ} (r R : ℝ) (q : Reduced.Space m) :
    HasFDerivAt (movingChart m r R) (movingLinear m r R) q :=
    (movingLinear m r R).hasFDerivAt.const_add (movingOffset m r)

 theorem movingChart_contDiff (m : ℕ) (r R : ℝ) : ContDiff ℝ ∞ (movingChart m r R) :=
    contDiff_const.add (movingLinear m r R).contDiff

 theorem movingInverseChart_contDiff (m : ℕ) (r R : ℝ) : ContDiff ℝ ∞ (movingInverseChart m r R) :=
    (movingInverseLinear m r R).contDiff.comp (contDiff_id.sub contDiff_const)

 theorem movingChart_left {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) :
    Function.LeftInverse (movingInverseChart m r R) (movingChart m r R) := by
  intro q
  change movingInverseLinear m r R ((movingOffset m r+movingLinear m r R q)-movingOffset m r)=q
  have hs : (movingOffset m r+movingLinear m r R q)-movingOffset m r=movingLinear m r R q := by abel
  rw [hs,movingLinear_left hR r]

 theorem movingChart_right {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) :
    Function.RightInverse (movingInverseChart m r R) (movingChart m r R) := by
  intro q
  change movingOffset m r+movingLinear m r R (movingInverseLinear m r R (q-movingOffset m r))=q
  rw [movingLinear_right hR r]
  abel

 def movingDiffeomorph (m : ℕ) (r R : ℝ) (hR : R≠0) :
    Reduced.Space m ≃ₘ[ℝ] Reduced.Space m where
  toEquiv := ⟨movingChart m r R,movingInverseChart m r R,movingChart_left hR r,movingChart_right hR r⟩
  contMDiff_toFun := (movingChart_contDiff m r R).contMDiff
  contMDiff_invFun := (movingInverseChart_contDiff m r R).contMDiff

 theorem movingDiffeomorph_apply {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) (q : Reduced.Space m) :
    movingDiffeomorph m r R hR q=movingChart m r R q := rfl

 theorem movingDiffeomorph_isInvertible {m : ℕ} {R : ℝ} (hR : R≠0) (r : ℝ) (q : Reduced.Space m) :
    (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (movingDiffeomorph m r R hR) q).IsInvertible :=
    (movingDiffeomorph m r R hR).isInvertible_mfderiv (x := q) (by simp)

#print axioms movingLinear_left
#print axioms movingLinear_right
#print axioms movingChart_hasFDerivAt
#print axioms movingChart_left
#print axioms movingChart_right
#print axioms movingDiffeomorph
#print axioms movingDiffeomorph_isInvertible
end
end RicciVerification.Blowdown
