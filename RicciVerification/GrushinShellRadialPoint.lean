module

public import RicciVerification.GrushinShellRayData
public import RicciVerification.GrushinReflectedHeightContraction

/-! Actual centered radial shell points at the fixed small taper width.
The interpolated ray coefficient stays between the true inner fraction and
one. Gauge identities prove membership in the actual parent minus the
INTERIOR of the actual inner section, including both closed boundaries. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def iShellRayCoefficient (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) : ℝ :=
    (1-(s : ℝ))*iShellInnerRayFraction z θ+(s : ℝ)

 theorem iShellRayCoefficient_bounds (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    iShellInnerRayFraction z θ≤ iShellRayCoefficient s z θ ∧ iShellRayCoefficient s z θ≤1 := by
  have hl := iShellInnerRayFraction_bounds z θ
  have h1 : 0≤1-iShellInnerRayFraction z θ := by linarith only [hl.2]
  have hlo := mul_nonneg s.property.1 h1
  have hhi := mul_nonneg (show 0≤1-(s : ℝ) by linarith only [s.property.2]) h1
  unfold iShellRayCoefficient
  constructor <;> nlinarith only [hlo,hhi]

 def iShellCenteredRadialPoint (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) : CrossSpace :=
    iShellRayCoefficient s z θ • iShellParentRayPoint z θ

 def iShellCenteredSlice (z : HorizontalLevel) : Set CrossSpace :=
    iCenteredParentSection z\interior (iTaperedCenteredSection iShellTaperWidth z)

 theorem iShellCenteredRadialPoint_parent_gauge (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    gauge (iCenteredParentSection z) (iShellCenteredRadialPoint s z θ)=iShellRayCoefficient s z θ := by
  have hcoef0 : 0≤ iShellRayCoefficient s z θ :=
    (iShellInnerRayFraction_bounds z θ).1.le.trans (iShellRayCoefficient_bounds s z θ).1
  rw [iShellCenteredRadialPoint,gauge_smul_of_nonneg hcoef0,iShellParentRayPoint_gauge,smul_eq_mul,mul_one]

 theorem iShellCenteredRadialPoint_inner_gauge (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    1≤gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellCenteredRadialPoint s z θ) := by
  have hcoef0 : 0≤ iShellRayCoefficient s z θ :=
    (iShellInnerRayFraction_bounds z θ).1.le.trans (iShellRayCoefficient_bounds s z θ).1
  have hg := iShellTaper_parent_ray_gap z (iShellParentRayPoint_frontier z θ)
  unfold iShellCenteredRadialPoint
  rw [gauge_smul_of_nonneg hcoef0]
  calc
    1=iShellInnerRayFraction z θ*gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ) :=
      (iShellInnerRayFraction_cancel z θ).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (iShellRayCoefficient_bounds s z θ).1 hg.1.le

 theorem iShellCenteredRadialPoint_mem (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) : iShellCenteredRadialPoint s z θ∈iShellCenteredSlice z := by
  have hp := iCenteredParentSection_common_kernel z
  have hparent : iShellCenteredRadialPoint s z θ∈iCenteredParentSection z := by
    apply (kernelGauge_le_one_iff_mem (ρ:=(1/2 : ℝ)) (by norm_num) hp.1 hp.2 (iCenteredParentSection_isClosed z)).mp
    rw [iShellCenteredRadialPoint_parent_gauge]
    exact (iShellRayCoefficient_bounds s z θ).2
  have hW := iShellTaperChoice.1
  have hρ0 : (0 : ℝ)<7*iShellTaperWidth/9900 := by positivity
  let ρ : NNReal := ⟨7*iShellTaperWidth/9900,hρ0.le⟩
  have hρ : 0<ρ := by change (0 : ℝ)<7*iShellTaperWidth/9900;exact hρ0
  have hk := iTaperedCenteredSection_common_kernel hW.le iShellTaperChoice.2.1 z
  refine ⟨hparent,?_⟩
  intro hi
  have h := (kernelGauge_lt_one_iff_mem_interior (E:=CrossSpace)
    (S:=iTaperedCenteredSection iShellTaperWidth z) (ρ:=ρ) hρ hk.1 hk.2).mpr hi
  exact (not_lt_of_ge (iShellCenteredRadialPoint_inner_gauge s z θ)) h

 theorem iShellCenteredSlice_norm_lower (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) : 7*iShellTaperWidth/9900≤‖u‖ := by
  have hW := iShellTaperChoice.1
  have hρ0 : (0 : ℝ)<7*iShellTaperWidth/9900 := by positivity
  let ρ : NNReal := ⟨7*iShellTaperWidth/9900,hρ0.le⟩
  have hρ : 0<ρ := by change (0 : ℝ)<7*iShellTaperWidth/9900;exact hρ0
  have hk := iTaperedCenteredSection_common_kernel hW.le iShellTaperChoice.2.1 z
  have hg : 1≤gauge (iTaperedCenteredSection iShellTaperWidth z) u := by
    apply not_lt.mp
    intro hi
    exact hu.2 ((kernelGauge_lt_one_iff_mem_interior (E:=CrossSpace)
      (S:=iTaperedCenteredSection iShellTaperWidth z) (ρ:=ρ) hρ hk.1 hk.2).mp hi)
  have hb := kernelGauge_norm_upper hρ0 hk.1 hk.2 u
  have h := (le_div_iff₀ hρ0).mp (hg.trans hb)
  simpa only [one_mul] using h

 theorem iShellCenteredRadialPoint_inner (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellCenteredRadialPoint ⟨0,by norm_num⟩ z θ=iShellInnerRayFraction z θ • iShellParentRayPoint z θ := by
  unfold iShellCenteredRadialPoint iShellRayCoefficient
  simp only [sub_zero,one_mul,add_zero]

 theorem iShellCenteredRadialPoint_outer (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    iShellCenteredRadialPoint ⟨1,by norm_num⟩ z θ=iShellParentRayPoint z θ := by
  unfold iShellCenteredRadialPoint iShellRayCoefficient
  simp only [sub_self,zero_mul,zero_add,one_smul]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellRayCoefficient
#print axioms RicciVerification.Grushin.Wu.iShellRayCoefficient_bounds
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint
#print axioms RicciVerification.Grushin.Wu.iShellCenteredSlice
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_parent_gauge
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_inner_gauge
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_mem
#print axioms RicciVerification.Grushin.Wu.iShellCenteredSlice_norm_lower
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_inner
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_outer
