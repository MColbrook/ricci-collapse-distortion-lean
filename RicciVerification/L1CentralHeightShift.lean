module

public import RicciVerification.L1BumpVertical
public import RicciVerification.L1CharacteristicTiles

/-! True quantitative central shifts in actual characteristic height.
Actual vertical flow monotonicity and the proved inverse-flow Lipschitz
bound give two-sided finite displacement estimates, without postulating
a coordinate Jacobian or an oscillation conclusion. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual finite vertical-flow displacement for every real time and
nonnegative shift, using genuine forward/inverse flow estimates. -/
theorem verticalFlow_shift_bounds (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s z t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-((K : ℝ)*|s|))*t ≤ verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z ∧
      verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z ≤ Real.exp ((K : ℝ)*|s|)*t := by
  have hz : 0 ≤ verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z := by
    exact sub_nonneg.mpr ((intrinsicFlow_vertical_strictMono ψ hψ x s).monotone (by linarith))
  have hu := (verticalFlow_lipschitz ψ hψ x s).dist_le_mul (z+t) z
  have hl := (verticalFlow_lipschitz ψ hψ (x+s) (-s)).dist_le_mul
    (verticalFlow ψ hψ x s (z+t)) (verticalFlow ψ hψ x s z)
  rw [verticalFlow_inverse,verticalFlow_inverse] at hl
  simp only [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg ht,abs_of_nonneg hz,abs_neg] at hu hl
  change verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z ≤ Real.exp ((K : ℝ)*|s|)*t at hu
  change t ≤ Real.exp ((K : ℝ)*|s|)*(verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z) at hl
  refine ⟨?_,hu⟩
  have hm := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-((K : ℝ)*|s|))).le
  have he : Real.exp (-((K : ℝ)*|s|))*Real.exp ((K : ℝ)*|s|) = 1 := by
    rw [←Real.exp_add]
    simp
  exact hm.trans_eq (by rw [←mul_assoc,he,one_mul])

/-- Actual finite displacement at any specified positive exponential
factor. The factor and small-time inequality are quantitative inputs. -/
theorem verticalFlow_shift_factor (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x s z t : ℝ) (ht : 0 ≤ t) {c : ℝ} (hc : 0 < c)
    (hsize : (K : ℝ)*|s| ≤ Real.log c) :
    (1/c)*t ≤ verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z ∧
      verticalFlow ψ hψ x s (z+t)-verticalFlow ψ hψ x s z ≤ c*t := by
  have hh := verticalFlow_shift_bounds ψ hψ x s z t ht
  have hhi : Real.exp ((K : ℝ)*|s|) ≤ c :=
    (Real.exp_le_exp.mpr hsize).trans_eq (Real.exp_log hc)
  have hlo : 1/c ≤ Real.exp (-((K : ℝ)*|s|)) := by
    have he : (1/c) = Real.exp (-(Real.log c)) := by rw [Real.exp_neg,Real.exp_log hc,one_div]
    rw [he]
    exact Real.exp_le_exp.mpr (neg_le_neg hsize)
  exact ⟨(mul_le_mul_of_nonneg_right hlo ht).trans hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right hhi ht)⟩

lemma characteristicHeight_eq_verticalFlow (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x : ℝ) (w : ℝ × ℝ) :
    characteristicHeight ψ hψ x w = verticalFlow ψ hψ w.1 (x-w.1) w.2 := by
  unfold characteristicHeight
  rw [intrinsicChart_inverse_mk]
  simp only [sub_zero]

/-- The actual central shift changes inverse characteristic height by
between three quarters and four thirds of its physical height, including
at all transverse positions and at every nonnegative shift. -/
theorem characteristicHeight_vertical_shift (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x W : ℝ) {w : ℝ × ℝ}
    (hw : w.1 ∈ Ioo x (x+W)) (hsize : (K : ℝ)*W ≤ Real.log (4/3 : ℝ))
    (t : ℝ) (ht : 0 ≤ t) :
    (3/4 : ℝ)*t ≤ characteristicHeight ψ hψ x (w.1,w.2+t)-characteristicHeight ψ hψ x w ∧
      characteristicHeight ψ hψ x (w.1,w.2+t)-characteristicHeight ψ hψ x w ≤ (4/3 : ℝ)*t := by
  have habs : |x-w.1| ≤ W := by rw [abs_of_nonpos (by linarith [hw.1])];linarith [hw.2]
  have hs : (K : ℝ)*|x-w.1| ≤ Real.log (4/3 : ℝ) :=
    (mul_le_mul_of_nonneg_left habs K.coe_nonneg).trans hsize
  rw [characteristicHeight_eq_verticalFlow,characteristicHeight_eq_verticalFlow]
  have hh := verticalFlow_shift_factor ψ hψ w.1 (x-w.1) w.2 t ht
    (by norm_num : (0 : ℝ) < 4/3) hs
  norm_num only [one_div_div,div_one] at hh
  exact hh

#print axioms verticalFlow_shift_bounds
#print axioms verticalFlow_shift_factor
#print axioms characteristicHeight_vertical_shift

end
end RicciVerification.L1Endpoint
