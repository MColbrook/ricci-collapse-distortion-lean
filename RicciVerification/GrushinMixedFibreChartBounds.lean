module

public import RicciVerification.GrushinMixedFibreChart

/-! True Euclidean bilateral bounds for the actual full-cylinder mixed-height
reparameterization. The transverse error is paid by a real same-height
intermediate point, not suppressed as an inverse-function regularity premise.
One constant is chosen before all pairs. These quantitative charts do not
assert starshape, angular parametrization or a complementary shell. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iMixedParameterHeight_abs_secant {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    {x y : parameterCylinder} (h0 : (x : UnitSpace) 0=(y : UnitSpace) 0)
    (h1 : (x : UnitSpace) 1=(y : UnitSpace) 1) :
    (δ/7)*|(x : UnitSpace) 2-(y : UnitSpace) 2|≤
      |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y| := by
  have hc : 0≤δ/7 := div_nonneg hδ0 (by norm_num)
  rcases le_total ((x : UnitSpace) 2) ((y : UnitSpace) 2) with hxy | hyx
  · have hs := iMixedParameterHeight_secant hδ0 hδ1 h0 h1 hxy
    have hg : iMixedParameterHeight hδ0 hδ1 x≤ iMixedParameterHeight hδ0 hδ1 y := by
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hxy)]
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_of_nonpos (sub_nonpos.mpr hg)]
    linarith
  · have hs := iMixedParameterHeight_secant hδ0 hδ1 h0.symm h1.symm hyx
    have hg : iMixedParameterHeight hδ0 hδ1 y≤ iMixedParameterHeight hδ0 hδ1 x := by
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hyx)]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_of_nonneg (sub_nonneg.mpr hg)]
    exact hs

 theorem iMixedParameterHeight_transverse_error {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (x y : parameterCylinder) :
    (δ/7)*|(x : UnitSpace) 2-(y : UnitSpace) 2|≤
      |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y|+
        2064*dist (crossCoordinates (x : UnitSpace)) (crossCoordinates (y : UnitSpace)) := by
  let w := parameterFibreAt x ⟨(y : UnitSpace) 2,y.property.2.2⟩
  have hs := iMixedParameterHeight_abs_secant hδ0 hδ1 (x:=x) (y:=w) rfl rfl
  change (δ/7)*|(x : UnitSpace) 2-(y : UnitSpace) 2|≤
    |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 w| at hs
  have hd : dist w y=dist (crossCoordinates (x : UnitSpace)) (crossCoordinates (y : UnitSpace)) := by
    change dist (joinCrossHeight (crossCoordinates (x : UnitSpace)) ((y : UnitSpace) 2))
      (y : UnitSpace)=_
    calc
      _ = dist (joinCrossHeight (crossCoordinates (x : UnitSpace)) ((y : UnitSpace) 2))
          (joinCrossHeight (crossCoordinates (y : UnitSpace)) ((y : UnitSpace) 2)) :=
        congrArg (dist _) (joinCrossHeight_crossCoordinates (y : UnitSpace)).symm
      _ = _ := dist_joinCrossHeight_same_height _ _ _
  have hl := (iMixedParameterHeight_lipschitz hδ0 hδ1).dist_le_mul w y
  change |iMixedParameterHeight hδ0 hδ1 w-iMixedParameterHeight hδ0 hδ1 y|≤(2064 : ℝ)*dist w y at hl
  rw [hd] at hl
  have ht : |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 w|≤
      |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y|+
      |iMixedParameterHeight hδ0 hδ1 w-iMixedParameterHeight hδ0 hδ1 y| := by
    calc
      _ = |(iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y)+
          (iMixedParameterHeight hδ0 hδ1 y-iMixedParameterHeight hδ0 hδ1 w)| := by congr 1;ring
      _ ≤ _ := by
        simpa only [abs_sub_comm (iMixedParameterHeight hδ0 hδ1 y) (iMixedParameterHeight hδ0 hδ1 w)] using
          abs_add_le (iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y)
            (iMixedParameterHeight hδ0 hδ1 y-iMixedParameterHeight hδ0 hδ1 w)
  linarith

 theorem iMixedFibreChartMap_upper {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (x y : parameterCylinder) :
    dist (iMixedFibreChartMap hδ0 hδ1 x) (iMixedFibreChartMap hδ0 hδ1 y)≤14449*dist x y := by
  have h := dist_le_cross_add_height (iMixedFibreChartMap hδ0 hδ1 x) (iMixedFibreChartMap hδ0 hδ1 y)
  rw [iMixedFibreChartMap_cross,iMixedFibreChartMap_cross,
    iMixedFibreChartMap_height,iMixedFibreChartMap_height,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ)<7)] at h
  have hl := (iMixedParameterHeight_lipschitz hδ0 hδ1).dist_le_mul x y
  change |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y|≤(2064 : ℝ)*dist x y at hl
  have hc : dist (crossCoordinates (x : UnitSpace)) (crossCoordinates (y : UnitSpace))≤dist x y :=
    crossCoordinates_dist_le _ _
  change dist (iMixedFibreChartMap hδ0 hδ1 x : UnitSpace) (iMixedFibreChartMap hδ0 hδ1 y : UnitSpace)≤_
  nlinarith

 theorem iMixedFibreChartMap_lower {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (x y : parameterCylinder) :
    dist x y≤(1+14449/δ)*dist (iMixedFibreChartMap hδ0.le hδ1 x) (iMixedFibreChartMap hδ0.le hδ1 y) := by
  let D := dist (iMixedFibreChartMap hδ0.le hδ1 x) (iMixedFibreChartMap hδ0.le hδ1 y)
  have hc : dist (crossCoordinates (x : UnitSpace)) (crossCoordinates (y : UnitSpace))≤D := by
    have h := crossCoordinates_dist_le (iMixedFibreChartMap hδ0.le hδ1 x) (iMixedFibreChartMap hδ0.le hδ1 y)
    rw [iMixedFibreChartMap_cross,iMixedFibreChartMap_cross] at h
    exact h
  have hz : 7*|iMixedParameterHeight hδ0.le hδ1 x-iMixedParameterHeight hδ0.le hδ1 y|≤D := by
    have h := coordinate_abs_sub_le_dist (iMixedFibreChartMap hδ0.le hδ1 x) (iMixedFibreChartMap hδ0.le hδ1 y) 2
    rw [iMixedFibreChartMap_height,iMixedFibreChartMap_height,←mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ)<7)] at h
    exact h
  have he := iMixedParameterHeight_transverse_error hδ0.le hδ1 x y
  have hscaled : δ*|(x : UnitSpace) 2-(y : UnitSpace) 2|≤14449*D := by nlinarith
  have hd : dist x y≤dist (crossCoordinates (x : UnitSpace)) (crossCoordinates (y : UnitSpace))+
      |(x : UnitSpace) 2-(y : UnitSpace) 2| := dist_le_cross_add_height _ _
  change dist x y≤(1+14449/δ)*D
  calc
    _ ≤ ((δ+14449)*D)/δ := (le_div_iff₀ hδ0).mpr (by nlinarith [mul_nonneg hδ0.le (sub_nonneg.mpr hc)])
    _ = _ := by field_simp [hδ0.ne'] <;> ring

 theorem iMixedFibreChart_inverse_bound {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (x y : parameterCylinder) :
    dist ((iMixedFibreChart hδ0 hδ1).symm x) ((iMixedFibreChart hδ0 hδ1).symm y)≤
      (1+14449/δ)*dist x y := by
  have h := iMixedFibreChartMap_lower hδ0 hδ1 ((iMixedFibreChart hδ0 hδ1).symm x)
    ((iMixedFibreChart hδ0 hδ1).symm y)
  rw [←iMixedFibreChart_apply hδ0 hδ1,←iMixedFibreChart_apply hδ0 hδ1,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_abs_secant
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_transverse_error
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_upper
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_lower
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_inverse_bound
