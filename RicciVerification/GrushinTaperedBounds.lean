module

public import RicciVerification.GrushinRadialParameterBounds

/-! Genuine bilateral metric bounds for the height-tapered cylinder map.
Uniform radial bounds and its proved32-Lipschitz parameter dependence
control the varying height, without assuming joint Lipschitz regularity. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem collarTaperWeight_abs_sub_le (s t : ℝ) :
    |collarTaperWeight s-collarTaperWeight t| ≤ |s-t| := by
  have hi := abs_min_sub_min_le_max s (49-s) t (49-t)
  have he : |(49-s)-(49-t)|=|s-t| := by rw [show (49-s)-(49-t)=-(s-t) by ring,abs_neg]
  rw [he,max_self] at hi
  have ho := abs_min_sub_min_le_max (1 : ℝ) (min s (49-s)) 1 (min t (49-t))
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at ho
  exact ho.trans hi

theorem collarTaperTarget_abs_sub_le {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius) (s t : ℝ) :
    |collarTaperTarget ε s-collarTaperTarget ε t| ≤ |s-t| := by
  rw [show collarTaperTarget ε s-collarTaperTarget ε t=
    -(collarInnerRadius-ε)*(collarTaperWeight s-collarTaperWeight t) by unfold collarTaperTarget;ring,
    abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hεi)]
  have hdiff : collarInnerRadius-ε ≤ 1 := by norm_num [collarInnerRadius];linarith
  calc
    _ ≤ (collarInnerRadius-ε)*|s-t| :=
      mul_le_mul_of_nonneg_left (collarTaperWeight_abs_sub_le s t) (sub_nonneg.mpr hεi)
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hdiff

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

theorem tapered_radial_dist_le (q : parameterCylinder) (x y : CollarCross) :
    dist ((taperedSqueezeData hε hεi q).radialHomeomorph x)
      ((taperedSqueezeData hε hεi q).radialHomeomorph y) ≤ 100*dist x y :=
  physicalSqueeze_radial_dist_le
    (hε.trans_le (collarTaperTarget_bounds hεi q.property.2.2).1)
    (collarTaperTarget_bounds hεi q.property.2.2).2 x y

theorem tapered_radial_dist_lower (q : parameterCylinder) (x y : CollarCross) :
    dist x y ≤ (2/ε)*dist ((taperedSqueezeData hε hεi q).radialHomeomorph x)
      ((taperedSqueezeData hε hεi q).radialHomeomorph y) := by
  have ht := collarTaperTarget_bounds hεi q.property.2.2
  have htp := hε.trans_le ht.1
  have h := physicalSqueeze_radial_dist_lower htp ht.2 x y
  have hc : 2/collarTaperTarget ε ((q : UnitSpace) 2) ≤ 2/ε :=
    (div_le_div_iff₀ htp hε).mpr (by nlinarith [ht.1])
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

theorem tapered_radial_parameter_dist_le (q q' : parameterCylinder) (x : CollarCross)
    (hx : ‖x‖ ≤ (3/7 : ℝ)) :
    dist ((taperedSqueezeData hε hεi q).radialHomeomorph x)
      ((taperedSqueezeData hε hεi q').radialHomeomorph x) ≤ 32*|(q : UnitSpace) 2-(q' : UnitSpace) 2| := by
  have ht := collarTaperTarget_bounds hεi q.property.2.2
  have ht' := collarTaperTarget_bounds hεi q'.property.2.2
  have h := physicalSqueeze_radial_parameter_dist_le (hε.trans_le ht.1) ht.2
    (hε.trans_le ht'.1) ht'.2 x hx
  exact h.trans (mul_le_mul_of_nonneg_left (collarTaperTarget_abs_sub_le hε hεi _ _) (by norm_num))

theorem taperedParameterMap_dist_le (q q' : parameterCylinder) :
    dist (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q') ≤ 300*dist q q' := by
  let A := (taperedSqueezeData hε hεi q).radialHomeomorph (collarCross q)
  let B := (taperedSqueezeData hε hεi q').radialHomeomorph (collarCross q')
  let C := (taperedSqueezeData hε hεi q).radialHomeomorph (collarCross q')
  have hcq' := (mem_parameterCylinder_iff_collarNorm (q' : UnitSpace)).mp q'.property
  have hf := tapered_radial_dist_le hε hεi q (collarCross q) (collarCross q')
  have hp := tapered_radial_parameter_dist_le hε hεi q q' (collarCross q') hcq'.1
  have htri := dist_triangle A C B
  have hcross := collarCross_dist_le (q : UnitSpace) (q' : UnitSpace)
  have hheight := coordinate_abs_sub_le_dist (q : UnitSpace) (q' : UnitSpace) 2
  have hj := collarJoin_dist_le A B ((q : UnitSpace) 2) ((q' : UnitSpace) 2)
  change dist (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q') ≤ _ at hj
  change dist A C ≤ _ at hf
  change dist C B ≤ _ at hp
  change dist (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q') ≤ 300*dist (q : UnitSpace) (q' : UnitSpace)
  nlinarith [dist_nonneg (x:=(q : UnitSpace)) (y:=(q' : UnitSpace))]

theorem taperedParameterMap_dist_lower (q q' : parameterCylinder) :
    dist q q' ≤ (200/ε)*dist (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q') := by
  let A := (taperedSqueezeData hε hεi q).radialHomeomorph (collarCross q)
  let B := (taperedSqueezeData hε hεi q').radialHomeomorph (collarCross q')
  let C := (taperedSqueezeData hε hεi q).radialHomeomorph (collarCross q')
  let D := dist (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q')
  have hcq' := (mem_parameterCylinder_iff_collarNorm (q' : UnitSpace)).mp q'.property
  have hp := tapered_radial_parameter_dist_le hε hεi q q' (collarCross q') hcq'.1
  have htri := dist_triangle A B C
  rw [dist_comm B C] at htri
  have hcross : dist A B ≤ D := by
    have h := collarCross_dist_le (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q')
    simpa only [A,B,D,taperedParameterMap,CollarSqueezeData.coordinateHomeomorph_cross] using h
  have hheight : |(q : UnitSpace) 2-(q' : UnitSpace) 2| ≤ D := by
    have h := coordinate_abs_sub_le_dist (taperedParameterMap hε hεi q) (taperedParameterMap hε hεi q') 2
    simpa only [taperedParameterMap_height] using h
  change dist C B ≤ _ at hp
  have hsum : dist A C ≤ 33*D := by linarith
  have hinv := (tapered_radial_dist_lower hε hεi q (collarCross q) (collarCross q')).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2/ε))
  have hinvε : ε*dist (collarCross q) (collarCross q') ≤ 66*D := by
    have h := mul_le_mul_of_nonneg_left hinv hε.le
    have he : ε*((2/ε)*(33*D))=66*D := by field_simp [hε.ne'];ring
    rw [he] at h
    exact h
  have hj := collarJoin_dist_le (collarCross q) (collarCross q') ((q : UnitSpace) 2) ((q' : UnitSpace) 2)
  rw [collarJoin_cross,collarJoin_cross] at hj
  have hjε := mul_le_mul_of_nonneg_left hj hε.le
  have he1 : ε ≤ 1 := hεi.trans (by norm_num [collarInnerRadius])
  have hhε : ε*|(q : UnitSpace) 2-(q' : UnitSpace) 2| ≤ D := by
    have h := mul_le_mul_of_nonneg_right he1 (abs_nonneg ((q : UnitSpace) 2-(q' : UnitSpace) 2))
    nlinarith
  change dist (q : UnitSpace) (q' : UnitSpace) ≤ (200/ε)*D
  rw [show (200/ε)*D=(200*D)/ε by ring]
  apply (le_div_iff₀ hε).mpr
  have hD : 0 ≤ D := dist_nonneg
  nlinarith

/-- Actual bilateral metric bound for the genuine endcap-fixed homeomorphism. -/
theorem taperedParameterHomeomorph_dist_bounds (q q' : parameterCylinder) :
    dist (taperedParameterHomeomorph hε hεi q) (taperedParameterHomeomorph hε hεi q') ≤ 300*dist q q' ∧
      dist q q' ≤ (200/ε)*dist (taperedParameterHomeomorph hε hεi q) (taperedParameterHomeomorph hε hεi q') := by
  constructor
  · exact taperedParameterMap_dist_le hε hεi q q'
  · exact taperedParameterMap_dist_lower hε hεi q q'

end RicciVerification.Grushin.Wu
end
