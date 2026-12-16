module

public import RicciVerification.BlowdownRescaling
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! The exact paper radial/group rescaling is a genuine global linear
diffeomorphism for every nonzero R. Its inverse is explicit. No metric
comparison or convergence conclusion is assumed from this coordinate fact. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def inverseRescaling (m : ℕ) (R : ℝ) : Reduced.Space m →L[ℝ] Reduced.Space m :=
    (R⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).prodMap
      (((paperA R/R) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
        (((paperA R/R) • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
          ((paperB R/R) • ContinuousLinearMap.id ℝ ℝ)))

 @[simp] theorem inverseRescaling_apply {m : ℕ} (R : ℝ) (q : Reduced.Space m) :
    inverseRescaling m R q=(R⁻¹ • q.1,(paperA R/R) • q.2.1,
      (paperA R/R) • q.2.2.1,(paperB R/R)*q.2.2.2) := rfl

 theorem inverseRescaling_left {m : ℕ} {R : ℝ} (hR : R ≠ 0) :
    Function.LeftInverse (inverseRescaling m R) (rescaling m R) := by
  intro q
  ext i <;> simp [inverseRescaling_apply,rescaling_apply,Pi.smul_apply,smul_eq_mul,hR,
    (paperA_pos R).ne',(paperB_pos R).ne'] <;> field_simp [hR,(paperA_pos R).ne',(paperB_pos R).ne']

 theorem inverseRescaling_right {m : ℕ} {R : ℝ} (hR : R ≠ 0) :
    Function.RightInverse (inverseRescaling m R) (rescaling m R) := by
  intro q
  ext i <;> simp [inverseRescaling_apply,rescaling_apply,Pi.smul_apply,smul_eq_mul,hR,
    (paperA_pos R).ne',(paperB_pos R).ne'] <;> field_simp [hR,(paperA_pos R).ne',(paperB_pos R).ne']

 def rescalingEquiv (m : ℕ) (R : ℝ) (hR : R ≠ 0) : Reduced.Space m ≃L[ℝ] Reduced.Space m :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective (rescaling m R).toLinearMap
      ⟨(inverseRescaling_left hR).injective,(inverseRescaling_right hR).surjective⟩)

 theorem rescalingEquiv_apply {m : ℕ} {R : ℝ} (hR : R ≠ 0) (q : Reduced.Space m) :
    rescalingEquiv m R hR q=rescaling m R q := rfl

 theorem rescalingEquiv_symm_apply {m : ℕ} {R : ℝ} (hR : R ≠ 0) (q : Reduced.Space m) :
    (rescalingEquiv m R hR).symm q=inverseRescaling m R q := by
  apply (rescalingEquiv m R hR).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,rescalingEquiv_apply]
  exact (inverseRescaling_right hR q).symm

 def rescalingDiffeomorph (m : ℕ) (R : ℝ) (hR : R ≠ 0) :
    Reduced.Space m ≃ₘ[ℝ] Reduced.Space m := (rescalingEquiv m R hR).toDiffeomorph

 theorem rescalingDiffeomorph_apply {m : ℕ} {R : ℝ} (hR : R ≠ 0) (q : Reduced.Space m) :
    rescalingDiffeomorph m R hR q=rescaling m R q := rfl

 theorem rescalingDiffeomorph_isInvertible {m : ℕ} {R : ℝ} (hR : R ≠ 0) (q : Reduced.Space m) :
    (mfderiv 𝓘(ℝ,Reduced.Space m) 𝓘(ℝ,Reduced.Space m) (rescalingDiffeomorph m R hR) q).IsInvertible :=
    (rescalingDiffeomorph m R hR).isInvertible_mfderiv (x := q) (by simp)

#print axioms inverseRescaling_left
#print axioms inverseRescaling_right
#print axioms rescalingEquiv
#print axioms rescalingDiffeomorph_isInvertible

end
end RicciVerification.Blowdown