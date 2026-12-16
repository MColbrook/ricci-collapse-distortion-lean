module

public import RicciVerification.GrushinTaperedParameter

/-! Genuine uniform radial coefficient and varying-parameter metric bounds.
All radii are the exact physical collar coordinates. The estimates concern
actual maps; no joint Lipschitz property is supplied as a hypothesis. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

namespace CollarSqueezeData
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem radial_parameter_dist_le (d e : CollarSqueezeData) (hi : d.inner=e.inner) (ho : d.outer=e.outer)
    (x : E) (hx : ‖x‖ ≤ d.outer) :
    dist (d.radialHomeomorph x) (e.radialHomeomorph x) ≤
      (|d.a-e.a|+|d.b-e.b|)*d.outer := by
  let θ := max (‖x‖-d.inner) 0/max ‖x‖ d.inner
  have hden : 0<max ‖x‖ d.inner := d.inner_pos.trans_le (le_max_right _ _)
  have hθ0 : 0 ≤ θ := div_nonneg (le_max_right _ _) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (max_le
    (by linarith [le_max_left ‖x‖ d.inner,d.inner_pos]) (le_max_of_le_right d.inner_pos.le))
  have hd : d.radialScale ‖x‖=(1-θ)*d.a+θ*d.b := by
    rw [radialScale,max_eq_right (sub_nonpos.mpr hx)]
    dsimp [θ]
    ring
  have he : e.radialScale ‖x‖=(1-θ)*e.a+θ*e.b := by
    rw [radialScale,←hi,←ho,max_eq_right (sub_nonpos.mpr hx)]
    dsimp [θ]
    ring
  have hscale : |d.radialScale ‖x‖-e.radialScale ‖x‖| ≤ |d.a-e.a|+|d.b-e.b| := by
    rw [hd,he,show (1-θ)*d.a+θ*d.b-((1-θ)*e.a+θ*e.b)=
      (1-θ)*(d.a-e.a)+θ*(d.b-e.b) by ring]
    have h := abs_add_le ((1-θ)*(d.a-e.a)) (θ*(d.b-e.b))
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ1),abs_of_nonneg hθ0] at h
    nlinarith [mul_nonneg hθ0 (abs_nonneg (d.a-e.a)),
      mul_nonneg (sub_nonneg.mpr hθ1) (abs_nonneg (d.b-e.b))]
  rw [d.radialHomeomorph_eq_scale,e.radialHomeomorph_eq_scale,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hscale hx (norm_nonneg x) (add_nonneg (abs_nonneg _) (abs_nonneg _))

end CollarSqueezeData

section Physical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε η : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)
    (hη : 0 < η) (hηi : η ≤ collarInnerRadius)

theorem physicalSqueeze_radial_parameter_dist_le (x : E) (hx : ‖x‖ ≤ (3/7 : ℝ)) :
    dist ((physicalSqueezeData ε hε hεi).radialHomeomorph x)
      ((physicalSqueezeData η hη hηi).radialHomeomorph x) ≤ 32*|ε-η| := by
  let d := physicalSqueezeData ε hε hεi
  let e := physicalSqueezeData η hη hηi
  have h := CollarSqueezeData.radial_parameter_dist_le d e rfl rfl x hx
  have ha : |d.a-e.a|=(175/72 : ℝ)*|ε-η| := by
    change |ε/(72/175 : ℝ)-η/(72/175 : ℝ)|=_
    rw [show ε/(72/175 : ℝ)-η/(72/175 : ℝ)=(175/72)*(ε-η) by ring,abs_mul]
    norm_num
  have hb : |d.b-e.b|=(175/3 : ℝ)*|ε-η| := by
    change |((3/7 : ℝ)-ε)/(3/7-72/175)-((3/7 : ℝ)-η)/(3/7-72/175)|=_
    rw [show ((3/7 : ℝ)-ε)/(3/7-72/175)-((3/7 : ℝ)-η)/(3/7-72/175)=(-175/3)*(ε-η) by norm_num;ring,abs_mul]
    norm_num
  rw [ha,hb] at h
  change dist (d.radialHomeomorph x) (e.radialHomeomorph x) ≤ ((175/72)*|ε-η|+(175/3)*|ε-η|)*(3/7) at h
  nlinarith [abs_nonneg (ε-η)]

theorem physicalSqueeze_radial_dist_le (x y : E) :
    dist ((physicalSqueezeData ε hε hεi).radialHomeomorph x)
      ((physicalSqueezeData ε hε hεi).radialHomeomorph y) ≤ 100*dist x y := by
  let d := physicalSqueezeData ε hε hεi
  have h := d.radialHomeomorph_lipschitz.dist_le_mul x y
  have hb : d.b ≤ 25 := by
    change ((3/7 : ℝ)-ε)/(3/7-72/175) ≤ 25
    norm_num
    linarith
  have hc : ((2*d.upperNN+d.upperNN : NNReal) : ℝ) ≤ 100 := by
    change 2*d.upperConstant+d.upperConstant ≤ 100
    dsimp [CollarSqueezeData.upperConstant]
    linarith [d.a_le_one]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

theorem physicalSqueeze_radial_dist_lower (x y : E) :
    dist x y ≤ (2/ε)*dist ((physicalSqueezeData ε hε hεi).radialHomeomorph x)
      ((physicalSqueezeData ε hε hεi).radialHomeomorph y) := by
  let d := physicalSqueezeData ε hε hεi
  have h := (d.radialHomeomorph_dist_bounds x y).2
  have ha : 1/d.a=collarInnerRadius/ε := by
    change 1/(ε/collarInnerRadius)=collarInnerRadius/ε
    field_simp [hε.ne',show collarInnerRadius≠0 by norm_num [collarInnerRadius]]
  have hc : ((2*d.inverseNN+d.inverseNN : NNReal) : ℝ) ≤ 2/ε := by
    change 2*(1/d.a)+(1/d.a) ≤ 2/ε
    rw [ha]
    have hn : (3 : ℝ)*collarInnerRadius ≤ 2 := by norm_num [collarInnerRadius]
    have hh := div_le_div_of_nonneg_right hn hε.le
    convert hh using 1 <;> ring
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end Physical
end RicciVerification.Grushin.Wu
end
