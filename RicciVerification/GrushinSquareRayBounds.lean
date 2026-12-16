module

public import RicciVerification.GrushinSquareRayParameter

/-! True Euclidean joint bound for arbitrary nonnegative square-ray radii.
The first radius is bounded by the original width3/7; the second radius
may be arbitrary. The radial movement term is retained explicitly. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem scaledSquareDirection_dist_bound {r s : ℝ} (hr0 : 0≤r) (hr : r≤3/7)
    (x y : sphere (0 : CrossSpace) 1) :
    dist (r • unitSquareDirection x) (s • unitSquareDirection y)≤4*dist x y+2*|r-s| := by
  have hd := unitSquareDirection_dist_bound x y
  rw [dist_eq_norm] at hd
  have h1 := mul_le_mul hr hd (norm_nonneg _) (by norm_num : (0 : ℝ)≤3/7)
  have h2 := mul_le_mul_of_nonneg_left (unitSquareDirection_norm y) (abs_nonneg (r-s))
  rw [dist_eq_norm,show r • unitSquareDirection x-s • unitSquareDirection y=
      r • (unitSquareDirection x-unitSquareDirection y)+(r-s) • unitSquareDirection y by rw [smul_sub,sub_smul];abel]
  have ht := norm_add_le (r • (unitSquareDirection x-unitSquareDirection y)) ((r-s) • unitSquareDirection y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr0] at ht
  nlinarith only [h1,h2,ht,dist_nonneg (x:=x) (y:=y)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.scaledSquareDirection_dist_bound
