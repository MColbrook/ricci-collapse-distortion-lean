module

public import RicciVerification.GrushinRoundCapAnnularPieces

/-! Two-point bounds for radially separated points of the actual cap.
Only exact radial squared bounds, the square-gauge Lipschitz estimate,
and Euclidean triangles are used. Zero inputs are included. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidCapProfile_far_gauge_ratio (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hsep : ‖y‖≤‖x‖/49) :
    7*crossGauge (roundSolidCapProfile y hy)≤3*crossGauge (roundSolidCapProfile x hx) := by
  have ha := roundSolidCapProfile_gauge_sq x hx
  have hb := roundSolidCapProfile_gauge_sq y hy
  have hs : (7*crossGauge (roundSolidCapProfile y hy))^2≤
      (3*crossGauge (roundSolidCapProfile x hx))^2 := by
    nlinarith only [ha.1,hb.2,hsep]
  exact (sq_le_sq₀ (mul_nonneg (by norm_num) (crossGauge_nonneg (roundSolidCapProfile y hy)))
    (mul_nonneg (by norm_num) (crossGauge_nonneg (roundSolidCapProfile x hx)))).mp hs

 theorem roundSolidCapProfile_far_lower (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hsep : ‖y‖≤‖x‖/49) :
    (dist x y)^2≤1000*‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2 := by
  have hratio := roundSolidCapProfile_far_gauge_ratio x y hx hy hsep
  have hgd := (le_abs_self (crossGauge (roundSolidCapProfile x hx)-crossGauge (roundSolidCapProfile y hy))).trans
    (crossGauge_difference_le_dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))
  have he : 4*crossGauge (roundSolidCapProfile x hx)≤
      7*dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy) := by
    linarith only [hratio,hgd]
  have he2 := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ)≤4) (crossGauge_nonneg (roundSolidCapProfile x hx))) he 2
  have hlo : ‖x‖≤(49/16 : ℝ)*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2 := by
    nlinarith only [he2,(roundSolidCapProfile_gauge_sq x hx).1]
  have hm := mul_le_mul_of_nonneg_left hlo (norm_nonneg x)
  have htri := dist_triangle x 0 y
  simp only [dist_zero_right,dist_zero_left] at htri
  have hsource : dist x y≤2*‖x‖ := by linarith only [htri,hsep,norm_nonneg x]
  have hs2 := pow_le_pow_left₀ (dist_nonneg (x:=x) (y:=y)) hsource 2
  have hn := mul_nonneg (norm_nonneg x) (sq_nonneg (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy)))
  nlinarith only [hm,hs2,hn]

 theorem roundSolidCapProfile_far_upper (x y : CrossSpace) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (hsep : ‖y‖≤‖x‖/49) :
    ‖x‖*(dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤1000*(dist x y)^2 := by
  have hnorm : ‖x‖-‖y‖≤dist x y := by
    have h := norm_sub_norm_le x y
    rwa [←dist_eq_norm] at h
  have hs : ‖x‖≤2*dist x y := by linarith only [hnorm,hsep,norm_nonneg x]
  have hs2 := pow_le_pow_left₀ (norm_nonneg x) hs 2
  have htri := dist_triangle (roundSolidCapProfile x hx) 0 (roundSolidCapProfile y hy)
  simp only [dist_zero_right,dist_zero_left] at htri
  have ht2 := pow_le_pow_left₀
    (dist_nonneg (x:=roundSolidCapProfile x hx) (y:=roundSolidCapProfile y hy)) htri 2
  have hdiff := sq_nonneg (‖roundSolidCapProfile x hx‖-‖roundSolidCapProfile y hy‖)
  have ht : (dist (roundSolidCapProfile x hx) (roundSolidCapProfile y hy))^2≤144*‖x‖ := by
    nlinarith only [ht2,hdiff,(roundSolidCapProfile_norm_sq x hx).2,
      (roundSolidCapProfile_norm_sq y hy).2,hsep,norm_nonneg x]
  have hm := mul_le_mul_of_nonneg_left ht (norm_nonneg x)
  nlinarith only [hm,hs2,sq_nonneg (dist x y)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_far_gauge_ratio
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_far_lower
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile_far_upper
