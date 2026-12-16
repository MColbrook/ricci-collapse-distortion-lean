module

public import RicciVerification.BergerBaseAlgebra
import Mathlib.Tactic.Module

/-! Bilinear packaging of the checked varying Berger connection difference.
The first input is the differentiated section value; the second is the
direction. This order matches `CovariantDerivative.addOneForm`.
The proof-producing module tactic is reused from pinned Mathlib.
-/

@[expose] public section

namespace RicciVerification.BergerBaseAlgebra
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def differenceMap (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E) (φ : E →ₗ[ℝ] E)
    (A B Ap Bp : ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun y :=
    { toFun := fun u => difference g R V φ A B Ap Bp u y
      map_add' u v := by
        simp only [difference, shape, horizontalVector, shapeForm, horizontal,
          map_add, LinearMap.add_apply, add_mul, mul_add, add_div, add_smul, smul_add]
        module
      map_smul' t u := by
        simp only [difference, shape, horizontalVector, shapeForm, horizontal,
          map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, id_eq, mul_div_assoc,
          smul_smul]
        module }
  map_add' y z := by
    ext u
    change difference g R V φ A B Ap Bp u (y + z) = difference g R V φ A B Ap Bp u y + difference g R V φ A B Ap Bp u z
    simp only [LinearMap.add_apply, difference, shape, horizontalVector, shapeForm,
      horizontal, map_add, add_mul, mul_add, add_div, add_smul, smul_add]
    module
  map_smul' t y := by
    ext u
    change difference g R V φ A B Ap Bp u (t • y) = t • difference g R V φ A B Ap Bp u y
    simp only [LinearMap.smul_apply, difference, shape, horizontalVector, shapeForm,
      horizontal, map_smul, smul_eq_mul, RingHom.id_apply, id_eq, mul_div_assoc, smul_smul]
    module

@[simp] theorem differenceMap_apply (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R V : E)
    (φ : E →ₗ[ℝ] E) (A B Ap Bp : ℝ) (y u : E) :
    differenceMap g R V φ A B Ap Bp y u = difference g R V φ A B Ap Bp u y := rfl

end
end RicciVerification.BergerBaseAlgebra
