module

public import RicciVerification.GrushinSquareDirectionBounds
public import RicciVerification.GrushinTaperedParentGap
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! Actual parent-boundary angular homeomorphisms about the SAME moving
original axis. Canonical translation homeomorphisms are reused, Mathlib
contributors, Apache2. The parent boundary is translated, not presumed
centered atzero. Its original radial square labels are retained.
Reflection and full-cap identity are proved as equalities of MAPS. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iParentSquareHomeomorph (z : HorizontalLevel) :
    referenceSectionRectangle (3 : ℝ) 3 0≃ₜiCenteredParentSection z :=
    (Homeomorph.subRight (originalHorizontalPoint zeroLabelParameter z)).subtype (by
      intro x
      change x∈referenceSectionRectangle (3 : ℝ) 3 0 ↔
        x-originalHorizontalPoint zeroLabelParameter z+originalHorizontalPoint zeroLabelParameter z∈referenceSectionRectangle 3 3 0
      rw [sub_add_cancel])

 theorem iParentSquareHomeomorph_apply (z : HorizontalLevel) (x : referenceSectionRectangle (3 : ℝ) 3 0) :
    (iParentSquareHomeomorph z x : CrossSpace)=(x : CrossSpace)-originalHorizontalPoint zeroLabelParameter z := rfl

 theorem iParentSquareHomeomorph_symm_apply (z : HorizontalLevel) (x : iCenteredParentSection z) :
    ((iParentSquareHomeomorph z).symm x : CrossSpace)=(x : CrossSpace)+originalHorizontalPoint zeroLabelParameter z := rfl

 def iParentFrontierHomeomorph (z : HorizontalLevel) :
    frontier (referenceSectionRectangle (3 : ℝ) 3 0)≃ₜfrontier (iCenteredParentSection z) :=
    closedSubsetFrontierHomeomorph (referenceSectionRectangle_square_isCompact (by norm_num)).isClosed
      (iCenteredParentSection_isClosed z) (iParentSquareHomeomorph z)

 theorem iParentFrontierHomeomorph_apply (z : HorizontalLevel) (x : frontier (referenceSectionRectangle (3 : ℝ) 3 0)) :
    (iParentFrontierHomeomorph z x : CrossSpace)=(x : CrossSpace)-originalHorizontalPoint zeroLabelParameter z := rfl

 theorem iParentFrontierHomeomorph_symm_apply (z : HorizontalLevel) (x : frontier (iCenteredParentSection z)) :
    ((iParentFrontierHomeomorph z).symm x : CrossSpace)=(x : CrossSpace)+originalHorizontalPoint zeroLabelParameter z := rfl

 def iParentRadialSphereHomeomorph (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜfrontier (iCenteredParentSection z) :=
    kernelRadialSphereHomeomorph (ρ:=(1/2 : NNReal)) (by norm_num)
      (iCenteredParentSection_common_kernel z).1 (iCenteredParentSection_common_kernel z).2
      ((NormedSpace.isVonNBounded_iff ℝ).mpr (iCenteredParentSection_isCompact z).isBounded)
      (iCenteredParentSection_isClosed z)

 theorem iParentRadialSphereHomeomorph_apply (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (iParentRadialSphereHomeomorph z x : CrossSpace)=
      (1/gauge (iCenteredParentSection z) (x : CrossSpace)) • (x : CrossSpace) :=
    kernelRadialSphereHomeomorph_apply _ _ _ _ (iCenteredParentSection_isClosed z) x

 theorem iParentRadialSphereHomeomorph_symm_apply (z : HorizontalLevel) (x : frontier (iCenteredParentSection z)) :
    ((iParentRadialSphereHomeomorph z).symm x : CrossSpace)=(1/‖(x : CrossSpace)‖) • (x : CrossSpace) :=
    kernelRadialSphereHomeomorph_symm_apply _ _ _ _ (iCenteredParentSection_isClosed z) x

 def iParentAngularHomeomorph (z : HorizontalLevel) : sphere (0 : CrossSpace) 1≃ₜsphere (0 : CrossSpace) 1 :=
    ((squareRadialSphereHomeomorph (r:=3) (by norm_num)).trans (iParentFrontierHomeomorph z)).trans
      (iParentRadialSphereHomeomorph z).symm

 theorem iParentAngularHomeomorph_apply (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (iParentAngularHomeomorph z x : CrossSpace)=
      (1/‖(3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z‖) •
        ((3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z) := by
  unfold iParentAngularHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,iParentRadialSphereHomeomorph_symm_apply]
  change (1/‖(squareRadialSphereHomeomorph (r:=3) (by norm_num) x : CrossSpace)-
      originalHorizontalPoint zeroLabelParameter z‖) •
      ((squareRadialSphereHomeomorph (r:=3) (by norm_num) x : CrossSpace)-originalHorizontalPoint zeroLabelParameter z)=_
  rw [squareRadialSphereHomeomorph_apply]
  change (1/‖((3 : ℝ)/crossGauge (x : CrossSpace)) • (x : CrossSpace)-
      originalHorizontalPoint zeroLabelParameter z‖) •
      (((3 : ℝ)/crossGauge (x : CrossSpace)) • (x : CrossSpace)-originalHorizontalPoint zeroLabelParameter z)=_
  have he : (3/crossGauge (x : CrossSpace)) • (x : CrossSpace)=(3 : ℝ) • unitSquareDirection x := by
    rw [unitSquareDirection,smul_smul]
    congr 1
    ring
  rw [he]

 theorem iParentAngularHomeomorph_reflection (z : HorizontalLevel) :
    iParentAngularHomeomorph (horizontalLevelReflection z)=iParentAngularHomeomorph z := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  rw [iParentAngularHomeomorph_apply,iParentAngularHomeomorph_apply,originalHorizontalPoint_reflection]

 theorem iParentAngularHomeomorph_stub (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    iParentAngularHomeomorph z=Homeomorph.refl _ := by
  have ha : originalHorizontalPoint zeroLabelParameter z=0 := by
    rcases hz with h | h
    · rw [originalHorizontalPoint_first_stub zeroLabelParameter z h]
      ext d;fin_cases d <;> rfl
    · rw [originalHorizontalPoint_last_stub zeroLabelParameter z h]
      ext d;fin_cases d <;> rfl
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  rw [iParentAngularHomeomorph_apply,ha,sub_zero]
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hg : 0<crossGauge (x : CrossSpace) := crossGauge_pos_of_norm_pos (by rw [hx];norm_num)
  have he : (3 : ℝ) • unitSquareDirection x=(3/crossGauge (x : CrossSpace)) • (x : CrossSpace) := by
    rw [unitSquareDirection,smul_smul]
    congr 1
    ring
  rw [he]
  have hc : 0<3/crossGauge (x : CrossSpace) := div_pos (by norm_num) hg
  have hn : ‖(3/crossGauge (x : CrossSpace)) • (x : CrossSpace)‖=3/crossGauge (x : CrossSpace) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,hx,mul_one]
  rw [hn,smul_smul,div_mul_cancel₀ _ hc.ne',one_smul]
  rfl

 theorem iCenteredParentSection_matching (z w : HorizontalLevel) {p : CrossSpace} (hp : p∈iCenteredParentSection z) :
    ∃q∈iCenteredParentSection w,‖p-q‖≤280000000*dist z w := by
  refine ⟨p+originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w,?_,?_⟩
  · change (p+originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w)+
      originalHorizontalPoint zeroLabelParameter w∈referenceSectionRectangle 3 3 0
    rw [sub_add_cancel]
    exact hp
  · rw [show p-(p+originalHorizontalPoint zeroLabelParameter z-originalHorizontalPoint zeroLabelParameter w)=
      originalHorizontalPoint zeroLabelParameter w-originalHorizontalPoint zeroLabelParameter z by abel,norm_sub_rev]
    exact originalHorizontalPoint_height_bound zeroLabelParameter z w

 theorem iParentBoundaryPoint_frontier (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    (3 : ℝ) • unitSquareDirection x-originalHorizontalPoint zeroLabelParameter z∈frontier (iCenteredParentSection z) := by
  have h := (iParentFrontierHomeomorph z (squareRadialSphereHomeomorph (r:=3) (by norm_num) x)).property
  have he : (squareRadialSphereHomeomorph (r:=3) (by norm_num) x : CrossSpace)=(3 : ℝ) • unitSquareDirection x := by
    rw [squareRadialSphereHomeomorph_apply,unitSquareDirection,smul_smul]
    change ((3 : ℝ)/crossGauge (x : CrossSpace)) • (x : CrossSpace)=
      ((3 : ℝ)*(1/crossGauge (x : CrossSpace))) • (x : CrossSpace)
    congr 1
    ring
  change (squareRadialSphereHomeomorph (r:=3) (by norm_num) x : CrossSpace)-
    originalHorizontalPoint zeroLabelParameter z∈frontier (iCenteredParentSection z) at h
  rw [he] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iParentSquareHomeomorph
#print axioms RicciVerification.Grushin.Wu.iParentSquareHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iParentSquareHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.iParentFrontierHomeomorph
#print axioms RicciVerification.Grushin.Wu.iParentFrontierHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iParentFrontierHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.iParentRadialSphereHomeomorph
#print axioms RicciVerification.Grushin.Wu.iParentRadialSphereHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iParentRadialSphereHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_reflection
#print axioms RicciVerification.Grushin.Wu.iParentAngularHomeomorph_stub
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_matching
#print axioms RicciVerification.Grushin.Wu.iParentBoundaryPoint_frontier
