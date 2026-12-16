module

public import RicciVerification.PointedGrowingScalarBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact error estimates for the actual Hopf-chart horizontal quadratic
form and central one-form. Cauchy--Schwarz is reused from Mathlib. These
are formulas in the genuine pulled-back metric, not curvature axioms. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 theorem hopf_horizontal_quadratic_bounds {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w h : HopfBlowup.Horizontal m) :
    ‖h‖^2/(1+κ*‖w‖^2)^2 ≤
        ‖h‖^2/(1+κ*‖w‖^2)-κ/(1+κ*‖w‖^2)^2*‖inner ℂ w h‖^2 ∧
      ‖h‖^2/(1+κ*‖w‖^2)-κ/(1+κ*‖w‖^2)^2*‖inner ℂ w h‖^2 ≤
        ‖h‖^2/(1+κ*‖w‖^2) := by
  let Q : ℝ := 1+κ*‖w‖^2
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hcs : ‖inner ℂ w h‖^2 ≤ ‖w‖^2*‖h‖^2 := by
    calc
      _ ≤ (‖w‖*‖h‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm w h) 2
      _ = _ := by ring
  have he : ‖h‖^2/Q-κ/Q^2*‖inner ℂ w h‖^2-‖h‖^2/Q^2 =
      κ/Q^2*(‖w‖^2*‖h‖^2-‖inner ℂ w h‖^2) := by
    field_simp [hQ.ne']
    dsimp only [Q]
    ring
  constructor
  · have hn := mul_nonneg (div_nonneg hκ (sq_nonneg Q)) (sub_nonneg.mpr hcs)
    change ‖h‖^2/Q^2 ≤ ‖h‖^2/Q-κ/Q^2*‖inner ℂ w h‖^2
    linarith only [he,hn]
  · exact sub_le_self _ (mul_nonneg (div_nonneg hκ (sq_nonneg Q)) (sq_nonneg _))

 theorem thetaForm_apply {p m : ℕ} (z : ℝ × Cartesian.Space p m)
    (v : Cartesian.Space p m) :
    thetaForm z v = centralDerivative z.2 v+
      1/(2*hopfQ z)*(complexRadialForm z.2 v).im := by
  simp [thetaForm]

 theorem thetaForm_sub_zero {p m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Cartesian.Space p m) :
    thetaForm (κ,q) v-thetaForm (0,q) v =
      -(κ*‖horizontalLinear p m q‖^2/(2*hopfQ (κ,q)))*
        (complexRadialForm q v).im := by
  have hQ : 0 < hopfQ (κ,q) := by dsimp only [hopfQ]; positivity
  rw [thetaForm_apply,thetaForm_apply,hopfQ_zero]
  field_simp [hQ.ne']
  dsimp only [hopfQ]
  ring

 theorem thetaForm_error {p m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Cartesian.Space p m) :
    |thetaForm (κ,q) v-thetaForm (0,q) v| ≤
      (κ/2)*‖horizontalLinear p m q‖^3*‖horizontalLinear p m v‖ := by
  let Q : ℝ := hopfQ (κ,q)
  have hQ1 : 1 ≤ Q := by
    dsimp only [Q,hopfQ]
    exact le_add_of_nonneg_right (mul_nonneg hκ (sq_nonneg _))
  have hQ : 0 < Q := zero_lt_one.trans_le hQ1
  have hco : 0 ≤ κ*‖horizontalLinear p m q‖^2/(2*Q) := by positivity
  have hc : κ*‖horizontalLinear p m q‖^2/(2*Q) ≤
      κ*‖horizontalLinear p m q‖^2/2 := by
    apply div_le_div_of_nonneg_left (mul_nonneg hκ (sq_nonneg _)) (by norm_num)
    linarith only [hQ1]
  have hi : |(complexRadialForm q v).im| ≤
      ‖horizontalLinear p m q‖*‖horizontalLinear p m v‖ :=
    by
      rw [complexRadialForm_apply]
      exact (Complex.abs_im_le_norm _).trans
        (norm_inner_le_norm (horizontalLinear p m q) (horizontalLinear p m v))
  rw [thetaForm_sub_zero hκ,abs_mul,abs_neg,abs_of_nonneg hco]
  calc
    _ ≤ (κ*‖horizontalLinear p m q‖^2/2)*
        (‖horizontalLinear p m q‖*‖horizontalLinear p m v‖) :=
      mul_le_mul hc hi (abs_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms hopf_horizontal_quadratic_bounds
#print axioms thetaForm_sub_zero
#print axioms thetaForm_error

end
end RicciVerification.Pointed
