module

public import RicciVerification.GrushinParentAngularBounds

/-! Actual radial data for the complementary shell at the explicitly
proved taper width1/10^12. The parent boundary ray is marked by the
original square direction about the SAME moving axis. Its inner fraction
is positive and at most1/2, by the already paid physical parent-ray gap. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 def iShellParentRayPoint (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) : CrossSpace :=
    (3 : ℝ) • unitSquareDirection θ-originalHorizontalPoint zeroLabelParameter z

 theorem iShellParentRayPoint_frontier (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellParentRayPoint z θ∈frontier (iCenteredParentSection z) :=
    iParentBoundaryPoint_frontier z θ

 theorem iShellParentRayPoint_norm_lower (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (1/2 : ℝ)≤‖iShellParentRayPoint z θ‖ := iParentBoundaryPoint_norm_lower z θ

 theorem iShellParentRayPoint_norm_upper (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    ‖iShellParentRayPoint z θ‖≤11 :=
    iCenteredParentSection_outer z ((iCenteredParentSection_isClosed z).closure_subset
      (iShellParentRayPoint_frontier z θ).1)

 theorem iShellParentRayPoint_gauge (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    gauge (iCenteredParentSection z) (iShellParentRayPoint z θ)=1 := by
  have hk := iCenteredParentSection_common_kernel z
  exact (kernelGauge_eq_one_iff_mem_frontier (E:=CrossSpace) (S:=iCenteredParentSection z)
    (x:=iShellParentRayPoint z θ) (ρ:=(1/2 : NNReal)) (by norm_num) hk.1 hk.2
    (iCenteredParentSection_isClosed z)).mpr (iShellParentRayPoint_frontier z θ)

 def iShellInnerRayFraction (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) : ℝ :=
    1/gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ)

 theorem iShellInnerRayFraction_bounds (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    0< iShellInnerRayFraction z θ ∧ iShellInnerRayFraction z θ≤1/2 := by
  have h := iShellTaper_parent_ray_gap z (iShellParentRayPoint_frontier z θ)
  exact ⟨div_pos (by norm_num) h.1,h.2⟩

 theorem iShellInnerRayFraction_cancel (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInnerRayFraction z θ*gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ)=1 := by
  have h := iShellTaper_parent_ray_gap z (iShellParentRayPoint_frontier z θ)
  unfold iShellInnerRayFraction
  exact div_mul_cancel₀ 1 h.1.ne'

 theorem iShellInnerRayFraction_frontier (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellInnerRayFraction z θ • iShellParentRayPoint z θ∈
      frontier (iTaperedCenteredSection iShellTaperWidth z) := by
  have hW := iShellTaperChoice.1
  have hρ0 : (0 : ℝ)<7*iShellTaperWidth/9900 := by positivity
  let ρ : NNReal := ⟨7*iShellTaperWidth/9900,hρ0.le⟩
  have hρ : 0<ρ := by change (0 : ℝ)<7*iShellTaperWidth/9900;exact hρ0
  have hk := iTaperedCenteredSection_common_kernel hW.le iShellTaperChoice.2.1 z
  have hg : gauge (iTaperedCenteredSection iShellTaperWidth z)
      (iShellInnerRayFraction z θ • iShellParentRayPoint z θ)=1 := by
    rw [gauge_smul_of_nonneg (iShellInnerRayFraction_bounds z θ).1.le]
    exact iShellInnerRayFraction_cancel z θ
  exact (kernelGauge_eq_one_iff_mem_frontier (E:=CrossSpace)
    (S:=iTaperedCenteredSection iShellTaperWidth z) (ρ:=ρ) hρ hk.1 hk.2
    (iTaperedCenteredSection_isCompact iShellTaperWidth z).isClosed).mp hg

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_frontier
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_norm_lower
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_norm_upper
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_gauge
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_bounds
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_cancel
#print axioms RicciVerification.Grushin.Wu.iShellInnerRayFraction_frontier
