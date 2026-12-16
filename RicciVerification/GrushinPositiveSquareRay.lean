module

public import RicciVerification.GrushinSquareDirectionBounds
public import RicciVerification.GrushinRadialNormalizationBounds

/-! Exact true Euclidean normalization and norm margins of positive
square-ray labels. The square gauge is1 on unitSquareDirection, while its
Euclidean norm can vary with direction. No identification of the two norms
is made. The zero-radius norm bound and positive-radius normalization have
separate explicit hypotheses. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem unitSquareDirection_crossGauge (x : sphere (0 : CrossSpace) 1) :
    crossGauge (unitSquareDirection x)=1 := by
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hg : 0<crossGauge (x : CrossSpace) := crossGauge_pos_of_norm_pos (by rw [hx];norm_num)
  rw [unitSquareDirection,crossGauge_smul,abs_of_pos (div_pos (by norm_num) hg),div_mul_cancel₀ _ hg.ne']

 theorem positiveSquareRay_norm_lower {r : ℝ} (hr : 0≤r) (x : sphere (0 : CrossSpace) 1) :
    r≤‖r • unitSquareDirection x‖ := by
  have h := crossGauge_le_norm (r • unitSquareDirection x)
  rw [crossGauge_smul,abs_of_nonneg hr,unitSquareDirection_crossGauge,mul_one] at h
  exact h

 theorem positiveSquareRay_normalize {r : ℝ} (hr : 0<r) (x : sphere (0 : CrossSpace) 1) :
    NormedSpace.normalize (r • unitSquareDirection x)=(x : CrossSpace) := by
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hg : 0<crossGauge (x : CrossSpace) := crossGauge_pos_of_norm_pos (by rw [hx];norm_num)
  rw [unitSquareDirection,smul_smul]
  rw [NormedSpace.normalize_smul_of_pos (mul_pos hr (div_pos (by norm_num) hg)),
    NormedSpace.normalize_eq_self_of_norm_eq_one hx]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unitSquareDirection_crossGauge
#print axioms RicciVerification.Grushin.Wu.positiveSquareRay_norm_lower
#print axioms RicciVerification.Grushin.Wu.positiveSquareRay_normalize
