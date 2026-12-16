module

public import RicciVerification.GrushinOriginalFibreOrder
public import RicciVerification.GrushinMixedTubeReflection

/-! Strict quantitative height order and endpoint values for EVERY actual
original labelled I fibre after the concrete ambient height deformation.
The parameter length49 and physical height7 are kept distinct. The entire
closed transverse square is included. This supplies height inversion, not
an assumed angular parametrization or complementary shell. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iOriginalTubeParameter_glued (q : parameterCylinder) :
    iOriginalTubeParameter (iClosedStripSystem.gluedHomeomorph q)=(q : UnitSpace) 2 := by
  unfold iOriginalTubeParameter
  rw [Homeomorph.symm_apply_apply]

 theorem iOriginalCoreHomeomorph_height_zero {q : parameterCylinder}
    (hq0 : (q : UnitSpace) 2=0) : (iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2=0 := by
  have hq : (q : UnitSpace)∈parameterStrip 0 := by
    refine ⟨q.property.1,q.property.2.1,?_⟩
    norm_num [hq0]
  have hm : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)∈iChildBlock 0 := by
    rw [iClosedStripSystem_glued_apply 0 q hq,←iStripPieceHomeomorph_apply 0 ⟨q,hq⟩]
    exact (iStripPieceHomeomorph 0 ⟨q,hq⟩).property
  have ht := iOriginalTubeParameter_eq_local 0 (iClosedStripSystem.gluedHomeomorph q) hm
  rw [iOriginalTubeParameter_glued,iLocalParameter_zero,hq0] at ht
  exact ht.symm

 theorem iOriginalCoreHomeomorph_height_top {q : parameterCylinder}
    (hq49 : (q : UnitSpace) 2=49) : (iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2=7 := by
  have hq : (q : UnitSpace)∈parameterStrip 48 := by
    refine ⟨q.property.1,q.property.2.1,?_⟩
    norm_num [hq49]
  have hm : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)∈iChildBlock 48 := by
    rw [iClosedStripSystem_glued_apply 48 q hq,←iStripPieceHomeomorph_apply 48 ⟨q,hq⟩]
    exact (iStripPieceHomeomorph 48 ⟨q,hq⟩).property
  have ht := iOriginalTubeParameter_eq_local 48 (iClosedStripSystem.gluedHomeomorph q) hm
  rw [iOriginalTubeParameter_glued,iLocalParameter_last,hq49] at ht
  linarith

 def iMixedParameterHeight {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) : ℝ :=
    iOriginalHeightHomeomorph hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph q) 2

 theorem iMixedParameterHeight_formula {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedParameterHeight hδ0 hδ1 q=
      (1-δ)*(iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2+δ*(q : UnitSpace) 2/7 := by
  rw [iMixedParameterHeight,iOriginalHeightHomeomorph_tube_height,iOriginalTubeParameter_glued]

 theorem iMixedParameterHeight_secant {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    {x y : parameterCylinder} (h0 : (x : UnitSpace) 0=(y : UnitSpace) 0)
    (h1 : (x : UnitSpace) 1=(y : UnitSpace) 1) (h2 : (x : UnitSpace) 2≤(y : UnitSpace) 2) :
    (δ/7)*((y : UnitSpace) 2-(x : UnitSpace) 2)≤
      iMixedParameterHeight hδ0 hδ1 y-iMixedParameterHeight hδ0 hδ1 x := by
  have h := iOriginalCoreHomeomorph_height_mono h0 h1 h2
  rw [iMixedParameterHeight_formula,iMixedParameterHeight_formula]
  nlinarith [mul_nonneg (show 0≤1-δ by linarith) (sub_nonneg.mpr h)]

 theorem iMixedParameterHeight_lipschitz {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    LipschitzWith 2064 (iMixedParameterHeight hδ0 hδ1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (coordinate_abs_sub_le_dist
    (iOriginalHeightHomeomorph hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph x))
    (iOriginalHeightHomeomorph hδ0 hδ1 (iClosedStripSystem.gluedHomeomorph y)) 2).trans
    (iOriginalHeightHomeomorph_upper hδ0 hδ1 _ _)
  change |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y|≤
    258*dist (iClosedStripSystem.gluedHomeomorph x : UnitSpace)
      (iClosedStripSystem.gluedHomeomorph y : UnitSpace) at h
  have hf : dist (iClosedStripSystem.gluedHomeomorph x : UnitSpace)
      (iClosedStripSystem.gluedHomeomorph y : UnitSpace)≤8*dist x y := iCore_forward_bound x y
  change |iMixedParameterHeight hδ0 hδ1 x-iMixedParameterHeight hδ0 hδ1 y|≤(2064 : ℝ)*dist x y
  nlinarith

 theorem iMixedParameterHeight_zero {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    {q : parameterCylinder} (hq0 : (q : UnitSpace) 2=0) : iMixedParameterHeight hδ0 hδ1 q=0 := by
  rw [iMixedParameterHeight_formula,iOriginalCoreHomeomorph_height_zero hq0,hq0]
  ring

 theorem iMixedParameterHeight_top {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    {q : parameterCylinder} (hq49 : (q : UnitSpace) 2=49) : iMixedParameterHeight hδ0 hδ1 q=7 := by
  rw [iMixedParameterHeight_formula,iOriginalCoreHomeomorph_height_top hq49,hq49]
  ring

 theorem iMixedParameterHeight_reflection {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : parameterCylinder) :
    iMixedParameterHeight hδ0 hδ1
      ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩=
      7-iMixedParameterHeight hδ0 hδ1 q := by
  have h := congrArg (fun p : UnitSpace => p 2) (iOriginalHeightHomeomorph_glued_reflection hδ0 hδ1 q)
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_glued
#print axioms RicciVerification.Grushin.Wu.iOriginalCoreHomeomorph_height_zero
#print axioms RicciVerification.Grushin.Wu.iOriginalCoreHomeomorph_height_top
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_formula
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_secant
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_lipschitz
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_zero
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_top
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_reflection
