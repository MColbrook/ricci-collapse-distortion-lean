module

public import RicciVerification.GrushinShellAuxiliaryAmbient

/-! Quantitative control of the ACTUAL ordered auxiliary ambient map and
its genuine inverse, from the already proved global C_eps and H99 bounds.
No affine or child-similarity behaviour is assumed of either auxiliary. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iTaperedPhysicalAmbient iOriginalHeightHomeomorph

 theorem iShellAuxiliaryAmbient_lipschitz :
    LipschitzWith (258*taperedAmbientNN iShellTaperEpsilon_bounds.1) iShellAuxiliaryAmbient := by
  have hh : LipschitzWith 258
      (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (iOriginalHeightHomeomorph_99_100_bounds x y).1
  unfold iShellAuxiliaryAmbient
  change LipschitzWith (258*taperedAmbientNN iShellTaperEpsilon_bounds.1)
    (fun q => iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
      (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2 q))
  simpa only [Function.comp_def] using hh.comp
    (iTaperedPhysicalAmbient_lipschitz iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2)

 theorem iShellAuxiliaryAmbient_symm_lipschitz :
    LipschitzWith (taperedAmbientNN iShellTaperEpsilon_bounds.1*12773) iShellAuxiliaryAmbient.symm := by
  have hh : LipschitzWith 12773
      (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)).symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (iOriginalHeightHomeomorph_99_100_bounds
      ((iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)).symm x)
      ((iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)).symm y)).2
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
    exact h
  unfold iShellAuxiliaryAmbient
  change LipschitzWith (taperedAmbientNN iShellTaperEpsilon_bounds.1*12773)
    (fun q => (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2).symm
      ((iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)).symm q))
  simpa only [Function.comp_def] using
    (iTaperedPhysicalAmbient_symm_lipschitz iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2).comp hh

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellAuxiliaryAmbient_symm_lipschitz
