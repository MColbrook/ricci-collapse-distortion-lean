module

public import RicciVerification.GrushinShellCenteredMarkedHomeomorph

/-! The radial inner frontier point after the relative angular correction
is exactly the ORIGINAL-LABEL section boundary point. Equality is obtained
from the genuine inner radial sphere homeomorphism, using both actual
frontier memberships. Equality of directions alone is not taken as an
ambient injectivity principle. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iRelativeAngularHomeomorph iOriginalAngularHomeomorph
  iParentAngularHomeomorph iTaperedSectionSphereHomeomorph iTaperedBoundaryPoint

 theorem iShellInnerMarkedRay_eq_taperedBoundaryPoint (w : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    iShellCenteredRadialPoint ⟨0,by norm_num⟩ w
      (iRelativeAngularHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w θ)=
      iTaperedBoundaryPoint iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ := by
  let ψ := iRelativeAngularHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w θ
  have hx : iShellCenteredRadialPoint ⟨0,by norm_num⟩ w ψ∈
      frontier (iTaperedCenteredSection iShellTaperWidth w) := by
    rw [iShellCenteredRadialPoint_inner]
    exact iShellInnerRayFraction_frontier w ψ
  have hy := iTaperedBoundaryPoint_frontier iShellTaperChoice.1
    (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ
  let x : frontier (iTaperedCenteredSection iShellTaperWidth w) :=
    ⟨iShellCenteredRadialPoint ⟨0,by norm_num⟩ w ψ,hx⟩
  let y : frontier (iTaperedCenteredSection iShellTaperWidth w) :=
    ⟨iTaperedBoundaryPoint iShellTaperChoice.1
      (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ,hy⟩
  have hn : NormedSpace.normalize (iShellCenteredRadialPoint ⟨0,by norm_num⟩ w ψ)=
      (iOriginalAngularHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w θ : CrossSpace) := by
    calc
      _ = (iParentAngularHomeomorph w ψ : CrossSpace) := iShellCenteredRadialPoint_normalize _ w ψ
      _ = _ := congrArg (fun q : sphere (0 : CrossSpace) 1 => (q : CrossSpace))
        (iRelativeAngularHomeomorph_matches iShellTaperChoice.1 iShellTaperChoice.2.1 w θ)
  have hm : NormedSpace.normalize (iTaperedBoundaryPoint iShellTaperChoice.1
      (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ)=
      (iOriginalAngularHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w θ : CrossSpace) := by
    rw [normalize_reciprocal_formula,iOriginalAngularHomeomorph_apply]
  have he : (iTaperedSectionSphereHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w).symm x=
      (iTaperedSectionSphereHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w).symm y := by
    apply Subtype.ext
    rw [iTaperedSectionSphereHomeomorph_symm_apply,iTaperedSectionSphereHomeomorph_symm_apply]
    change (1/‖iShellCenteredRadialPoint ⟨0,by norm_num⟩ w ψ‖) • iShellCenteredRadialPoint ⟨0,by norm_num⟩ w ψ=
      (1/‖iTaperedBoundaryPoint iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ‖) •
        iTaperedBoundaryPoint iShellTaperChoice.1 (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ
    rw [←normalize_reciprocal_formula,←normalize_reciprocal_formula]
    exact hn.trans hm.symm
  have ho : x=y := (iTaperedSectionSphereHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w).symm.injective he
  exact congrArg (fun q : frontier (iTaperedCenteredSection iShellTaperWidth w) => (q : CrossSpace)) ho

 theorem iShellCenteredMarkedHomeomorph_inner_point (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellCenteredMarkedHomeomorph ((⟨0,by norm_num⟩,θ),z) : CrossSpace×HorizontalLevel)=
      let w := iSourceBoundaryLevel iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1) z θ
      (iTaperedBoundaryPoint iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1) w θ,w) := by
  rw [iShellCenteredMarkedHomeomorph_inner]
  dsimp only
  rw [iShellInnerMarkedRay_eq_taperedBoundaryPoint]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellInnerMarkedRay_eq_taperedBoundaryPoint
#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph_inner_point
