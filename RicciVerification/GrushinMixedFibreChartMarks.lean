module

public import RicciVerification.GrushinMixedFibreChart

/-! Markings and reflection of the actual mixed height reparameterization.
All identities concern the genuine original parameter cylinder and retain
its transverse labels. Endcap agreement is proved explicitly; no lateral
identity, angular homeomorphism or framed-shell extension is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def parameterReflection (q : parameterCylinder) : parameterCylinder :=
    ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩

 theorem parameterReflection_involution (q : parameterCylinder) : parameterReflection (parameterReflection q)=q := by
  apply Subtype.ext
  exact parameterLongitudinalReflection_involution q

 theorem iMixedFibreChartMap_reflection {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedFibreChartMap hδ0 hδ1 (parameterReflection q)=
      parameterReflection (iMixedFibreChartMap hδ0 hδ1 q) := by
  apply Subtype.ext
  ext r
  fin_cases r
  · rfl
  · rfl
  · change 7*iMixedParameterHeight hδ0 hδ1
      ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩=
      49-7*iMixedParameterHeight hδ0 hδ1 q
    rw [iMixedParameterHeight_reflection]
    ring

 theorem iMixedFibreChart_reflection {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedFibreChart hδ0 hδ1 (parameterReflection q)=parameterReflection (iMixedFibreChart hδ0 hδ1 q) :=
    iMixedFibreChartMap_reflection hδ0.le hδ1 q

 theorem iMixedFibreChart_inverse_reflection {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    (iMixedFibreChart hδ0 hδ1).symm (parameterReflection q)=
      parameterReflection ((iMixedFibreChart hδ0 hδ1).symm q) := by
  apply (iMixedFibreChart hδ0 hδ1).injective
  rw [Homeomorph.apply_symm_apply,iMixedFibreChart_reflection,Homeomorph.apply_symm_apply]

 theorem iMixedFibreChart_inverse_cross {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    crossCoordinates ((iMixedFibreChart hδ0 hδ1).symm q)=crossCoordinates (q : UnitSpace) := by
  have h := iMixedFibreChartMap_cross hδ0.le hδ1 ((iMixedFibreChart hδ0 hδ1).symm q)
  rw [←iMixedFibreChart_apply hδ0 hδ1,Homeomorph.apply_symm_apply] at h
  exact h.symm

 theorem iMixedFibreChart_inverse_height {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedParameterHeight hδ0.le hδ1 ((iMixedFibreChart hδ0 hδ1).symm q)=(q : UnitSpace) 2/7 := by
  have h := iMixedFibreChartMap_height hδ0.le hδ1 ((iMixedFibreChart hδ0 hδ1).symm q)
  rw [←iMixedFibreChart_apply hδ0 hδ1,Homeomorph.apply_symm_apply] at h
  linarith

 theorem iMixedFibreChart_fix_endcaps {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) {q : parameterCylinder}
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=49) : iMixedFibreChart hδ0 hδ1 q=q := by
  rw [iMixedFibreChart_apply]
  apply Subtype.ext
  ext r
  fin_cases r
  · rfl
  · rfl
  · change 7*iMixedParameterHeight hδ0.le hδ1 q=(q : UnitSpace) 2
    rcases hq with hq | hq
    · rw [iMixedParameterHeight_zero hδ0.le hδ1 hq,hq]
      norm_num
    · rw [iMixedParameterHeight_top hδ0.le hδ1 hq,hq]
      norm_num

 theorem iMixedFibreChart_inverse_fix_endcaps {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ<1) {q : parameterCylinder}
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=49) : (iMixedFibreChart hδ0 hδ1).symm q=q := by
  apply (iMixedFibreChart hδ0 hδ1).injective
  rw [Homeomorph.apply_symm_apply,iMixedFibreChart_fix_endcaps hδ0 hδ1 hq]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.parameterReflection_involution
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChartMap_reflection
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_reflection
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_inverse_reflection
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_inverse_cross
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_inverse_height
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_fix_endcaps
#print axioms RicciVerification.Grushin.Wu.iMixedFibreChart_inverse_fix_endcaps
