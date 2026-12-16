module

public import RicciVerification.HeisenbergLie
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! Differential of the concrete Heisenberg left translations and the
contact frame. The derivatives are actual Frechet derivatives; the
contact-form calculation is consequently an invariance statement for
tangent vectors, rather than a formal bracket table. -/

@[expose] public section

open scoped BigOperators ContDiff
namespace RicciVerification
noncomputable section

def heisYCoordinate {m : ℕ} (j : Fin m) : HeisenbergCoordinates m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ((Fin m → ℝ) × ℝ)))

@[simp] theorem heisYCoordinate_apply {m : ℕ} (j : Fin m)
    (h : HeisenbergCoordinates m) : heisYCoordinate j h = h.2.1 j := rfl

def heisLeftLinear {m : ℕ} (h : HeisenbergCoordinates m) :
    HeisenbergCoordinates m →L[ℝ] HeisenbergCoordinates m :=
  ContinuousLinearMap.id ℝ (HeisenbergCoordinates m) +
    (heisCentralInjection m).comp (∑ j, h.1 j • heisYCoordinate j)

@[simp] theorem heisLeftLinear_apply {m : ℕ}
    (h v : HeisenbergCoordinates m) :
    heisLeftLinear h v = (v.1, v.2.1, v.2.2 + ∑ j, h.1 j * v.2.1 j) := by
  ext <;> simp [heisLeftLinear, Prod.fst_sum, Prod.snd_sum]

def heisLeftTranslation {m : ℕ} (h k : HeisenbergCoordinates m) :
    HeisenbergCoordinates m := h + heisLeftLinear h k

@[simp] theorem heisLeftTranslation_apply {m : ℕ}
    (h k : HeisenbergCoordinates m) :
    heisLeftTranslation h k =
      (h.1 + k.1, h.2.1 + k.2.1, h.2.2 + k.2.2 + ∑ j, h.1 j * k.2.1 j) := by
  ext <;> simp [heisLeftTranslation, add_assoc]

theorem hasFDerivAt_heisLeftTranslation {m : ℕ}
    (h k : HeisenbergCoordinates m) :
    HasFDerivAt (heisLeftTranslation h) (heisLeftLinear h) k := by
  exact (heisLeftLinear h).hasFDerivAt.const_add h

@[simp] theorem fderiv_heisLeftTranslation {m : ℕ}
    (h k : HeisenbergCoordinates m) :
    fderiv ℝ (heisLeftTranslation h) k = heisLeftLinear h :=
  (hasFDerivAt_heisLeftTranslation h k).fderiv

theorem contDiff_heisLeftTranslation {m : ℕ}
    (h : HeisenbergCoordinates m) (n : ℕ∞ω) :
    ContDiff ℝ n (heisLeftTranslation h) :=
  contDiff_const.add (heisLeftLinear h).contDiff

theorem heisTheta_left_invariant {m : ℕ} (h k v : HeisenbergCoordinates m) :
    heisTheta (heisLeftTranslation h k) (fderiv ℝ (heisLeftTranslation h) k v) =
      heisTheta k v := by
  simp only [fderiv_heisLeftTranslation, heisLeftLinear_apply,
    heisLeftTranslation_apply, heisTheta, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem heisXField_left_invariant {m : ℕ} (j : Fin m)
    (h k : HeisenbergCoordinates m) :
    fderiv ℝ (heisLeftTranslation h) k (heisXField j k) =
      heisXField j (heisLeftTranslation h k) := by
  simp [heisXField]

theorem heisYField_left_invariant {m : ℕ} (j : Fin m)
    (h k : HeisenbergCoordinates m) :
    fderiv ℝ (heisLeftTranslation h) k (heisYField j k) =
      heisYField j (heisLeftTranslation h k) := by
  classical
  simp [Pi.single_apply, add_comm]

theorem heisZField_left_invariant {m : ℕ} (h k : HeisenbergCoordinates m) :
    fderiv ℝ (heisLeftTranslation h) k (heisZField k) =
      heisZField (heisLeftTranslation h k) := by
  simp [heisZField]

end
end RicciVerification
