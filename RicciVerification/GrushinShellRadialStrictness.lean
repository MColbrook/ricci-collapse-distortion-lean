module

public import RicciVerification.GrushinShellRadialBounds

/-! Strictly positive radial time is outside the actual CLOSED inner body.
At fixed height and direction the true Euclidean radial point has the
small explicit time bound11; this pays inner-boundary approximation in the
literal relative closed complement, including the closed cap levels. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 theorem iShellRayCoefficient_inner_strict (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hs : 0<(s : ℝ)) :
    iShellInnerRayFraction z θ< iShellRayCoefficient s z θ := by
  have hl := iShellInnerRayFraction_bounds z θ
  have hd : 0<1-iShellInnerRayFraction z θ := by linarith only [hl.2]
  have hm := mul_pos hs hd
  unfold iShellRayCoefficient
  nlinarith only [hm]

 theorem iShellCenteredRadialPoint_inner_gauge_strict (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hs : 0<(s : ℝ)) :
    1<gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellCenteredRadialPoint s z θ) := by
  have hp := iShellTaper_parent_ray_gap z (iShellParentRayPoint_frontier z θ)
  have hc : 0≤ iShellRayCoefficient s z θ :=
    (iShellInnerRayFraction_bounds z θ).1.le.trans (iShellRayCoefficient_bounds s z θ).1
  unfold iShellCenteredRadialPoint
  rw [gauge_smul_of_nonneg hc]
  change 1< iShellRayCoefficient s z θ*gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ)
  rw [←iShellInnerRayFraction_cancel z θ]
  exact mul_lt_mul_of_pos_right (iShellRayCoefficient_inner_strict s z θ hs) hp.1

 theorem iShellCenteredRadialPoint_not_mem_inner (s : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) (hs : 0<(s : ℝ)) :
    iShellCenteredRadialPoint s z θ∉iTaperedCenteredSection iShellTaperWidth z := by
  intro hu
  exact (not_lt_of_ge (gauge_le_one_of_mem hu)) (iShellCenteredRadialPoint_inner_gauge_strict s z θ hs)

 theorem iShellCenteredRadialPoint_time_bound (s t : AngularContractionTime) (z : HorizontalLevel)
    (θ : sphere (0 : CrossSpace) 1) :
    dist (iShellCenteredRadialPoint s z θ) (iShellCenteredRadialPoint t z θ)≤11*dist s t := by
  have hl := iShellInnerRayFraction_bounds z θ
  have hd0 : 0≤1-iShellInnerRayFraction z θ := by linarith only [hl.2]
  have hd1 : 1-iShellInnerRayFraction z θ≤1 := by linarith only [hl.1]
  have he : iShellRayCoefficient s z θ-iShellRayCoefficient t z θ=
      ((s : ℝ)-(t : ℝ))*(1-iShellInnerRayFraction z θ) := by
    unfold iShellRayCoefficient
    ring
  unfold iShellCenteredRadialPoint
  rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,he,abs_mul,abs_of_nonneg hd0]
  change |(s : ℝ)-(t : ℝ)| *(1-iShellInnerRayFraction z θ)*‖iShellParentRayPoint z θ‖≤11*|(s : ℝ)-(t : ℝ)|
  have hm := mul_le_mul_of_nonneg_left hd1 (abs_nonneg ((s : ℝ)-(t : ℝ)))
  calc
    _ ≤ (|(s : ℝ)-(t : ℝ)| *1)*‖iShellParentRayPoint z θ‖ :=
      mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    _ = |(s : ℝ)-(t : ℝ)| * ‖iShellParentRayPoint z θ‖ := by ring
    _ ≤ |(s : ℝ)-(t : ℝ)| *11 :=
      mul_le_mul_of_nonneg_left (iShellParentRayPoint_norm_upper z θ) (abs_nonneg _)
    _ = _ := by ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellRayCoefficient_inner_strict
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_inner_gauge_strict
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_not_mem_inner
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_time_bound
