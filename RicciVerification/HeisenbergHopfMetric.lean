module

public import RicciVerification.HeisenbergHopfCoordinates
import Mathlib.Tactic.Ring

/-! Exact real horizontal pairing and source Heisenberg metric under the
actual polynomial Hopf coordinate change. The supplied scalar coefficients
are arbitrary, so later specialization to the exact source warps loses no
normalization or cross term. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.HeisenbergHopf
noncomputable section

 theorem re_inner_horizontal {m : ℕ} (u v : RealCoordinates m) :
    (inner ℂ (horizontalLinear m u) (horizontalLinear m v)).re =
      (∑ i, u.1 i*v.1 i)+(∑ i, u.2.1 i*v.2.1 i) := by
  rw [PiLp.inner_apply]
  change Complex.reCLM (∑ i, inner ℂ (horizontalLinear m u i) (horizontalLinear m v i)) = _
  rw [map_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [horizontalLinear_apply,Complex.mul_re]
  ring

 theorem horizontal_norm_sq {m : ℕ} (v : RealCoordinates m) :
    ‖horizontalLinear m v‖^2 = (∑ i, v.1 i^2)+(∑ i, v.2.1 i^2) := by
  rw [←real_inner_self_eq_norm_sq,EuclideanSpace.real_inner_eq_re_inner,re_inner_horizontal]
  simp only [pow_two]
 theorem source_group_metric_pairing {m : ℕ} (a b : ℝ) (q u v : RealCoordinates m) :
    a^2*(inner ℂ (fderiv ℝ coordinates q u).1 (fderiv ℝ coordinates q v).1).re+
      b^2*((fderiv ℝ coordinates q u).2+
        (inner ℂ (coordinates q).1 (fderiv ℝ coordinates q u).1).im/2)*
        ((fderiv ℝ coordinates q v).2+
          (inner ℂ (coordinates q).1 (fderiv ℝ coordinates q v).1).im/2) =
      a^2*((∑ i, u.1 i*v.1 i)+(∑ i, u.2.1 i*v.2.1 i))+
        b^2*(u.2.2-∑ i, q.1 i*u.2.1 i)*(v.2.2-∑ i, q.1 i*v.2.1 i) := by
  rw [contact_form_limit,contact_form_limit,coordinates_fderiv]
  simp only [ContinuousLinearMap.prod_apply,re_inner_horizontal]

#print axioms re_inner_horizontal
#print axioms horizontal_norm_sq
#print axioms source_group_metric_pairing

end
end RicciVerification.HeisenbergHopf
