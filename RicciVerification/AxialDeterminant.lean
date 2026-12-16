module

public import TauCeti.LinearAlgebra.BilinearForm.DetRatio
public import TauCeti.LinearAlgebra.Determinant.RankOne

/-! Algebra for the Hopf volume density. The determinant calculation reuses
Tau Ceti's basis independent Gram determinant ratios and scalar plus rank one
determinant lemma (The Tau Ceti contributors, 2026, Apache 2.0).
The unit vector is measured in the specified reference form, so no background
inner product or global tangent frame is implicitly identified with the round metric. -/
@[expose] public section
open LinearMap (BilinForm)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace RicciVerification.Volume
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

 theorem detRatio_compLeft (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (L : V →ₗ[ℝ] V) : B.detRatio (B.compLeft L) = LinearMap.det L := by
  classical
  rw [(Module.finBasis ℝ V).bilinFormDetRatio_eq, BilinForm.toMatrix_compLeft, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix]
  exact mul_div_cancel_right₀ _ ((BilinForm.nondegenerate_iff_det_ne_zero
    (Module.finBasis ℝ V)).1 hB)

 def axialEndomorphism (B : BilinForm ℝ V) (u : V) (a b : ℝ) : V →ₗ[ℝ] V :=
  a • 1 + ((b-a) • B u).smulRight u

 def axialForm (B : BilinForm ℝ V) (u : V) (a b : ℝ) : BilinForm ℝ V :=
  B.compLeft (axialEndomorphism B u a b)

 theorem axialForm_apply (B : BilinForm ℝ V) (u v w : V) (a b : ℝ) :
    axialForm B u a b v w = a * B v w + (b-a) * (B u v * B u w) := by
  simp [axialForm, axialEndomorphism, BilinForm.compLeft_apply, mul_assoc]

 theorem detRatio_axialForm (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (u : V) (hu : B u u = 1) (m : ℕ)
    (hdim : Module.finrank ℝ V = 2*m+1) (a b : ℝ) :
    B.detRatio (axialForm B u a b) = a^(2*m) * b := by
  rw [axialForm, detRatio_compLeft B hB]
  unfold axialEndomorphism
  rw [LinearMap.det_smul_one_add_smulRight (by omega), hdim]
  simp [hu]

 variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]

 theorem detRatio_prod_axialForm (A : BilinForm ℝ W) (hA : A.Nondegenerate)
    (B : BilinForm ℝ V) (hB : B.Nondegenerate) (u : V) (hu : B u u = 1)
    (m : ℕ) (hdim : Module.finrank ℝ V = 2*m+1) (a b : ℝ) :
    (A.prod B).detRatio (A.prod (axialForm B u a b)) = a^(2*m) * b := by
  rw [BilinForm.detRatio_prod, BilinForm.detRatio_self A hA,
    detRatio_axialForm B hB u hu m hdim, one_mul]

end
end RicciVerification.Volume

#print axioms RicciVerification.Volume.detRatio_compLeft
#print axioms RicciVerification.Volume.axialEndomorphism
#print axioms RicciVerification.Volume.axialForm
#print axioms RicciVerification.Volume.axialForm_apply
#print axioms RicciVerification.Volume.detRatio_axialForm
#print axioms RicciVerification.Volume.detRatio_prod_axialForm
