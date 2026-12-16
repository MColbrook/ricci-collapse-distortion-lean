module

public import RicciVerification.GrushinRoundLeafPairBounds

/-! Explicit same-height projection of a finite source leaf to radius
exactly1/49. This reuses the actual earlier cap threshold point. Its two
source legs are bounded by e and2e against any inner point, respectively. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundCapThresholdPoint_distance_outer (y : CrossSpace) (hr : (1/49 : ℝ)≤‖y‖) :
    dist y (roundCapThresholdPoint y)=‖y‖-(1/49 : ℝ) := by
  have hy : 0<‖y‖ := (by norm_num : (0 : ℝ)<1/49).trans_le hr
  have hc : (1/(49*‖y‖) : ℝ)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hr])
  have he : y-roundCapThresholdPoint y=(1-1/(49*‖y‖) : ℝ) • y := by
    unfold roundCapThresholdPoint
    rw [sub_smul,one_smul]
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hc)]
  field_simp [hy.ne'] <;> ring

 def roundSolidInterfaceProjection (q : roundSolidCylinder)
    (hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) : roundSolidCylinder :=
    ⟨joinCrossHeight (roundCapThresholdPoint (crossCoordinates (q : UnitSpace))) ((q : UnitSpace) 2),by
      constructor
      · rw [crossCoordinates_joinCrossHeight,roundCapThresholdPoint_norm _ ((by norm_num : (0 : ℝ)<1/49).trans_le hq)]
        norm_num
      · exact q.property.2⟩

 theorem roundSolidInterfaceProjection_apply (q : roundSolidCylinder)
    (hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    (roundSolidInterfaceProjection q hq : UnitSpace)=
      joinCrossHeight (roundCapThresholdPoint (crossCoordinates (q : UnitSpace))) ((q : UnitSpace) 2) := rfl

 theorem roundSolidInterfaceProjection_cross_norm (q : roundSolidCylinder)
    (hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    ‖crossCoordinates (roundSolidInterfaceProjection q hq : UnitSpace)‖=(1/49 : ℝ) := by
  rw [roundSolidInterfaceProjection_apply,crossCoordinates_joinCrossHeight,
    roundCapThresholdPoint_norm _ ((by norm_num : (0 : ℝ)<1/49).trans_le hq)]

 theorem roundSolidInterfaceProjection_distance (q : roundSolidCylinder)
    (hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    dist (q : UnitSpace) (roundSolidInterfaceProjection q hq : UnitSpace)=
      ‖crossCoordinates (q : UnitSpace)‖-(1/49 : ℝ) := by
  calc
    _=dist (joinCrossHeight (crossCoordinates (q : UnitSpace)) ((q : UnitSpace) 2))
        (joinCrossHeight (roundCapThresholdPoint (crossCoordinates (q : UnitSpace))) ((q : UnitSpace) 2)) := by
      rw [joinCrossHeight_crossCoordinates,roundSolidInterfaceProjection_apply]
    _=dist (crossCoordinates (q : UnitSpace)) (roundCapThresholdPoint (crossCoordinates (q : UnitSpace))) :=
      dist_joinCrossHeight_same_height _ _ _
    _=_ := roundCapThresholdPoint_distance_outer _ hq

 theorem roundSolidInterfaceProjection_legs (q p : roundSolidCylinder)
    (hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) (hp : ‖crossCoordinates (p : UnitSpace)‖≤1/49) :
    (dist (q : UnitSpace) (roundSolidInterfaceProjection q hq : UnitSpace)≤dist (q : UnitSpace) (p : UnitSpace)) ∧
    (dist (p : UnitSpace) (roundSolidInterfaceProjection q hq : UnitSpace)≤2*dist (q : UnitSpace) (p : UnitSpace)) := by
  have h := roundSolid_cross_norm_le_norm_add_dist q p
  have hleg : dist (q : UnitSpace) (roundSolidInterfaceProjection q hq : UnitSpace)≤dist (q : UnitSpace) (p : UnitSpace) := by
    rw [roundSolidInterfaceProjection_distance]
    linarith only [h,hp]
  refine ⟨hleg,?_⟩
  have ht := dist_triangle (p : UnitSpace) (q : UnitSpace) (roundSolidInterfaceProjection q hq : UnitSpace)
  rw [dist_comm (p : UnitSpace) (q : UnitSpace)] at ht
  linarith only [ht,hleg]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCapThresholdPoint_distance_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidInterfaceProjection
#print axioms RicciVerification.Grushin.Wu.roundSolidInterfaceProjection_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidInterfaceProjection_cross_norm
#print axioms RicciVerification.Grushin.Wu.roundSolidInterfaceProjection_distance
#print axioms RicciVerification.Grushin.Wu.roundSolidInterfaceProjection_legs
