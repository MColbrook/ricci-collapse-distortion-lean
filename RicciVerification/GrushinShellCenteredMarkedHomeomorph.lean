module

public import RicciVerification.GrushinShellHeightTotalHomeomorph
public import RicciVerification.GrushinShellAngularTotalHomeomorph
public import RicciVerification.GrushinShellRadialBundleHomeomorph

/-! Compose the actual height, angular and radial homeomorphisms in that
order. The target is the entire actual centered physical shell bundle.
The inner formula retains the original angular label through its relative
marking at the COMPUTED physical height. Uncentering, literal 3D complement
identification and the final original tube boundary matching are separate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellHeightTotalHomeomorph iShellAngularTotalHomeomorph
  iShellRadialBundleHomeomorph

 def iShellCenteredMarkedHomeomorph :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜiShellCenteredBundle :=
    (iShellHeightTotalHomeomorph iShellTaperChoice.1
      (iSmallTaperWidth_le_original iShellTaperChoice.2.1)).trans
      ((iShellAngularTotalHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1).trans iShellRadialBundleHomeomorph)

 theorem iShellCenteredMarkedHomeomorph_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellCenteredMarkedHomeomorph a : CrossSpace×HorizontalLevel)=
      let w := iShellInterpolatedLevel iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1) a.1.1 a.2 a.1.2
      (iShellCenteredRadialPoint a.1.1 w
        (iRelativeAngularContraction iShellTaperChoice.1 iShellTaperChoice.2.1 a.1.1 w a.1.2),w) := by
  dsimp only
  unfold iShellCenteredMarkedHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,iShellHeightTotalHomeomorph_apply,
    iShellAngularTotalHomeomorph_apply,iShellRadialBundleHomeomorph_apply]

 theorem iShellCenteredMarkedHomeomorph_bilateral_lipschitz :
    ∃D : NNReal,1≤D ∧ LipschitzWith D iShellCenteredMarkedHomeomorph ∧
      LipschitzWith D iShellCenteredMarkedHomeomorph.symm := by
  obtain ⟨C,_hC,hf,hi⟩ :=
    iShellAngularTotalHomeomorph_bilateral_lipschitz iShellTaperChoice.1 iShellTaperChoice.2.1
  let A : NNReal := (10 ^ 45)*(C*50000)
  let B : NNReal := 100002*(C*(10 ^ 63))
  let D : NNReal := max 1 (max A B)
  have hA : A≤D := (le_max_left A B).trans (le_max_right 1 (max A B))
  have hB : B≤D := (le_max_right A B).trans (le_max_right 1 (max A B))
  have hforward : LipschitzWith A (fun p => iShellRadialBundleHomeomorph
      (iShellAngularTotalHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1
        (iShellHeightTotalHomeomorph iShellTaperChoice.1
          (iSmallTaperWidth_le_original iShellTaperChoice.2.1) p))) := by
    simpa only [A,Function.comp_def] using iShellRadialBundleHomeomorph_lipschitz.comp
      (hf.comp (iShellHeightTotalHomeomorph_lipschitz iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1)))
  have hinverse : LipschitzWith B (fun q =>
      (iShellHeightTotalHomeomorph iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1)).symm
        ((iShellAngularTotalHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1).symm
          (iShellRadialBundleHomeomorph.symm q))) := by
    simpa only [B,Function.comp_def] using
      (iShellHeightTotalHomeomorph_inverse_lipschitz iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1)).comp
        (hi.comp iShellRadialBundleHomeomorph_inverse_lipschitz)
  refine ⟨D,le_max_left 1 (max A B),?_,?_⟩
  · unfold iShellCenteredMarkedHomeomorph
    change LipschitzWith D (fun p => iShellRadialBundleHomeomorph
      (iShellAngularTotalHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1
        (iShellHeightTotalHomeomorph iShellTaperChoice.1
          (iSmallTaperWidth_le_original iShellTaperChoice.2.1) p)))
    exact hforward.weaken hA
  · unfold iShellCenteredMarkedHomeomorph
    change LipschitzWith D (fun q =>
      (iShellHeightTotalHomeomorph iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1)).symm
        ((iShellAngularTotalHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1).symm
          (iShellRadialBundleHomeomorph.symm q)))
    exact hinverse.weaken hB

 theorem iShellCenteredMarkedHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellCenteredMarkedHomeomorph ((⟨0,by norm_num⟩,θ),z) : CrossSpace×HorizontalLevel)=
      let w := iSourceBoundaryLevel iShellTaperChoice.1
        (iSmallTaperWidth_le_original iShellTaperChoice.2.1) z θ
      (iShellCenteredRadialPoint ⟨0,by norm_num⟩ w
        (iRelativeAngularHomeomorph iShellTaperChoice.1 iShellTaperChoice.2.1 w θ),w) := by
  dsimp only
  unfold iShellCenteredMarkedHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,iShellHeightTotalHomeomorph_inner,
    iShellAngularTotalHomeomorph_inner,iShellRadialBundleHomeomorph_apply]

 theorem iShellCenteredMarkedHomeomorph_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellCenteredMarkedHomeomorph ((⟨1,by norm_num⟩,θ),z) : CrossSpace×HorizontalLevel)=
      (iShellParentRayPoint z θ,z) := by
  unfold iShellCenteredMarkedHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,iShellHeightTotalHomeomorph_outer,
    iShellAngularTotalHomeomorph_outer,iShellRadialBundleHomeomorph_apply,iShellCenteredRadialPoint_outer]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iShellCenteredMarkedHomeomorph_outer
