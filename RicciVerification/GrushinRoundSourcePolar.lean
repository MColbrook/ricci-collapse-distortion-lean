module

public import RicciVerification.GrushinFiniteLRoundShellHomeomorph

/-! Full polar source parameterization of the original closed round
annulus, with inner radius1/49. The direction keeps the original round
angle, and the physical chart later applies its actual corner rotation. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iRoundShellSourceParameter_cross_norm
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    ‖crossCoordinates (iRoundShellSourceParameter a : UnitSpace)‖=iRoundShellRadius a.1.1 := by
  have hr : 0< iRoundShellRadius a.1.1 := (by norm_num : (0 : ℝ)<1/49).trans_le (iRoundShellRadius_bounds a.1.1).1
  change ‖crossCoordinates (iRoundShellSourcePoint a)‖=_
  rw [iRoundShellSourcePoint,crossCoordinates_joinCrossHeight,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    mem_sphere_zero_iff_norm.mp a.1.2.property,mul_one]

 theorem iRoundShellSourceParameter_surjective : Function.Surjective iRoundShellSourceParameter := by
  intro q
  let r : ℝ := ‖crossCoordinates (q : UnitSpace)‖
  have hr : 0<r := (by norm_num : (0 : ℝ)<1/49).trans_le q.property.1.1
  let s : AngularContractionTime := ⟨(49*r-1)/48,by
    constructor <;> linarith only [q.property.1.1,q.property.1.2]⟩
  let θ : sphere (0 : CrossSpace) 1 := ⟨(1/r) • crossCoordinates (q : UnitSpace),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hr)]
    change (1/r)*r=1
    field_simp [hr.ne']⟩
  let z : HorizontalLevel := ⟨7*(q : UnitSpace) 2,by
    constructor <;> linarith only [q.property.2.1,q.property.2.2]⟩
  have hs : iRoundShellRadius s=r := by dsimp [iRoundShellRadius,s];ring
  refine ⟨((s,θ),z),?_⟩
  apply Subtype.ext
  change joinCrossHeight (iRoundShellRadius s • ((1/r) • crossCoordinates (q : UnitSpace)))
    ((7*(q : UnitSpace) 2)/7)=(q : UnitSpace)
  rw [hs,smul_smul,show r*(1/r)=1 by field_simp [hr.ne'],one_smul,
    show (7*(q : UnitSpace) 2)/7=(q : UnitSpace) 2 by ring]
  exact joinCrossHeight_crossCoordinates _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iRoundShellSourceParameter_cross_norm
#print axioms RicciVerification.Grushin.Wu.iRoundShellSourceParameter_surjective
