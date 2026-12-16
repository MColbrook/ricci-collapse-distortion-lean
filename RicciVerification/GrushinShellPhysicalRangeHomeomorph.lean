module

public import RicciVerification.GrushinShellPhysicalBounds
public import Mathlib.Topology.Homeomorph.Lemmas

/-! A genuine bilipschitz homeomorphism onto the physical map's ACTUAL
Euclidean3-space range. Canonical IsEmbedding.toHomeomorph supplies its
actual inverse (Mathlib Homeomorph.Lemmas, Apache-2.0; retained notices).
Compactness of the proved parameter source gives a closed physical range.
The literal closed-complement equality is a separate geometric statement. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellMarkedPhysicalPoint

 def iShellPhysicalRangeHomeomorph :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜrange iShellMarkedPhysicalPoint :=
    iShellMarkedPhysicalPoint_isEmbedding.toHomeomorph

 theorem iShellPhysicalRangeHomeomorph_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellPhysicalRangeHomeomorph a : UnitSpace)=iShellMarkedPhysicalPoint a := rfl

 theorem iShellPhysicalRangeHomeomorph_bilateral_lipschitz :
    ∃K : NNReal,1≤K ∧ LipschitzWith K iShellPhysicalRangeHomeomorph ∧
      LipschitzWith K iShellPhysicalRangeHomeomorph.symm := by
  obtain ⟨K,hK,hf,hi⟩ := iShellMarkedPhysicalPoint_bilateral_lipschitz_antilipschitz
  refine ⟨K,hK,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (iShellPhysicalRangeHomeomorph a : UnitSpace) (iShellPhysicalRangeHomeomorph b : UnitSpace)≤(K : ℝ)*dist a b
    rw [iShellPhysicalRangeHomeomorph_apply,iShellPhysicalRangeHomeomorph_apply]
    exact hf.dist_le_mul a b
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    have h := hi.le_mul_dist (iShellPhysicalRangeHomeomorph.symm u) (iShellPhysicalRangeHomeomorph.symm v)
    have hu : iShellMarkedPhysicalPoint (iShellPhysicalRangeHomeomorph.symm u)=(u : UnitSpace) := by
      have he := congrArg (fun q : range iShellMarkedPhysicalPoint => (q : UnitSpace))
        (iShellPhysicalRangeHomeomorph.apply_symm_apply u)
      simpa only [iShellPhysicalRangeHomeomorph_apply] using he
    have hv : iShellMarkedPhysicalPoint (iShellPhysicalRangeHomeomorph.symm v)=(v : UnitSpace) := by
      have he := congrArg (fun q : range iShellMarkedPhysicalPoint => (q : UnitSpace))
        (iShellPhysicalRangeHomeomorph.apply_symm_apply v)
      simpa only [iShellPhysicalRangeHomeomorph_apply] using he
    rw [hu,hv] at h
    change dist (iShellPhysicalRangeHomeomorph.symm u) (iShellPhysicalRangeHomeomorph.symm v)≤
      (K : ℝ)*dist (u : UnitSpace) (v : UnitSpace)
    exact h

 theorem iShellMarkedPhysicalPoint_range_isCompact : IsCompact (range iShellMarkedPhysicalPoint) := by
  letI : CompactSpace AngularContractionTime := isCompact_iff_compactSpace.mp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  letI : CompactSpace HorizontalLevel := isCompact_iff_compactSpace.mp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 7))
  letI : CompactSpace (sphere (0 : CrossSpace) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : CrossSpace) 1)
  obtain ⟨K,_hK,hf,_hi⟩ := iShellMarkedPhysicalPoint_bilateral_lipschitz_antilipschitz
  exact isCompact_range hf.continuous

 theorem iShellMarkedPhysicalPoint_range_isClosed : IsClosed (range iShellMarkedPhysicalPoint) :=
    iShellMarkedPhysicalPoint_range_isCompact.isClosed

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellPhysicalRangeHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellPhysicalRangeHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellPhysicalRangeHomeomorph_bilateral_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_range_isCompact
#print axioms RicciVerification.Grushin.Wu.iShellMarkedPhysicalPoint_range_isClosed
