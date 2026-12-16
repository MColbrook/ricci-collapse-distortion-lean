module

public import RicciVerification.GrushinShellPhysicalDensity
public import RicciVerification.GrushinShellPhysicalRangeHomeomorph

/-! A genuine bilipschitz homeomorphism onto the LITERAL closed complement
closure(I parent minus H99(C_eps(original core))). Compact closed range
and fixed-physical-height radial density prove the exact target equality,
including cap fibres. The original source annulus and undoing both auxiliary
ambient homeomorphisms remain separate obligations. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellMarkedPhysicalPoint

 theorem iShellPhysicalRange_eq_closedComplement :
    range iShellMarkedPhysicalPoint=
      closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) := by
  apply Subset.antisymm
  · exact iShellPhysicalRange_subset_complement_closure
  · exact closure_minimal iShellActualComplement_subset_physicalRange iShellMarkedPhysicalPoint_range_isClosed

 def iShellClosedPhysicalHomeomorph :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜ
      closure (iBlock\iActualTaperedDeformedTube iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) :=
    iShellPhysicalRangeHomeomorph.trans (Homeomorph.setCongr iShellPhysicalRange_eq_closedComplement)

 theorem iShellClosedPhysicalHomeomorph_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellClosedPhysicalHomeomorph a : UnitSpace)=iShellMarkedPhysicalPoint a := by
  unfold iShellClosedPhysicalHomeomorph
  rw [Homeomorph.trans_apply]
  exact iShellPhysicalRangeHomeomorph_apply a

 theorem iShellClosedPhysicalHomeomorph_bilateral_lipschitz :
    ∃K : NNReal,1≤K ∧ LipschitzWith K iShellClosedPhysicalHomeomorph ∧
      LipschitzWith K iShellClosedPhysicalHomeomorph.symm := by
  obtain ⟨K,hK,hf,hi⟩ := iShellMarkedPhysicalPoint_bilateral_lipschitz_antilipschitz
  refine ⟨K,hK,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (iShellClosedPhysicalHomeomorph a : UnitSpace) (iShellClosedPhysicalHomeomorph b : UnitSpace)≤(K : ℝ)*dist a b
    rw [iShellClosedPhysicalHomeomorph_apply,iShellClosedPhysicalHomeomorph_apply]
    exact hf.dist_le_mul a b
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    have h := hi.le_mul_dist (iShellClosedPhysicalHomeomorph.symm u) (iShellClosedPhysicalHomeomorph.symm v)
    have hu : iShellMarkedPhysicalPoint (iShellClosedPhysicalHomeomorph.symm u)=(u : UnitSpace) := by
      have he := congrArg (fun q : closure (iBlock\iActualTaperedDeformedTube
          iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) => (q : UnitSpace))
        (iShellClosedPhysicalHomeomorph.apply_symm_apply u)
      simpa only [iShellClosedPhysicalHomeomorph_apply] using he
    have hv : iShellMarkedPhysicalPoint (iShellClosedPhysicalHomeomorph.symm v)=(v : UnitSpace) := by
      have he := congrArg (fun q : closure (iBlock\iActualTaperedDeformedTube
          iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2) => (q : UnitSpace))
        (iShellClosedPhysicalHomeomorph.apply_symm_apply v)
      simpa only [iShellClosedPhysicalHomeomorph_apply] using he
    rw [hu,hv] at h
    change dist (iShellClosedPhysicalHomeomorph.symm u) (iShellClosedPhysicalHomeomorph.symm v)≤
      (K : ℝ)*dist (u : UnitSpace) (v : UnitSpace)
    exact h

 theorem iShellClosedPhysicalHomeomorph_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellClosedPhysicalHomeomorph ((⟨0,by norm_num⟩,θ),z) : UnitSpace)=
      iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
        (iTaperedPhysicalAmbient iShellTaperEpsilon_bounds.1 iShellTaperEpsilon_bounds.2
          (iClosedStripSystem.gluedHomeomorph
            (squareRayCylinderParameter (r:=3/7) (by norm_num) (le_refl _) z θ) : UnitSpace)) := by
  rw [iShellClosedPhysicalHomeomorph_apply,iShellMarkedPhysicalPoint_inner]

 theorem iShellClosedPhysicalHomeomorph_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellClosedPhysicalHomeomorph ((⟨1,by norm_num⟩,θ),z) : UnitSpace)=
      joinCrossHeight ((3 : ℝ) • unitSquareDirection θ) (z : ℝ) := by
  rw [iShellClosedPhysicalHomeomorph_apply,iShellMarkedPhysicalPoint_outer]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellPhysicalRange_eq_closedComplement
#print axioms RicciVerification.Grushin.Wu.iShellClosedPhysicalHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellClosedPhysicalHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellClosedPhysicalHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellClosedPhysicalHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iShellClosedPhysicalHomeomorph_outer
