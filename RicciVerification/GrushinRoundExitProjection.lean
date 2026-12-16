module

public import RicciVerification.GrushinRoundExitReflection

/-! Actual EXIT projection and genuine source top-cap preimage for both
finite prototypes. The L point reflection retains its affine translation.
No equivariance of the shell map away from the cap is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundExitProjection (k : Bool) (p : UnitSpace) : UnitSpace :=
    roundPrototypeReflection k (roundEntryProjection (roundPrototypeReflection k p))

 theorem roundExitProjection_distance (k : Bool) (p : UnitSpace) :
    dist p (roundExitProjection k p)=|curveExit (roundPrototypeCurveKind k) p| := by
  have h := roundPrototypeReflection_dist k (roundPrototypeReflection k p) (roundEntryProjection (roundPrototypeReflection k p))
  rw [roundPrototypeReflection_involutive] at h
  change dist p (roundExitProjection k p)=_ at h
  rw [h,roundEntryProjection_distance,roundPrototypeReflection_entry]

 theorem roundPrototypeShell_cap_one_reflected (k : Bool) (x : CrossSpace)
    (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) :
    roundPrototypeShell k (roundSolidCapAnnulus x hr hx true)=
      roundPrototypeReflection k (joinCrossHeight (markedCrossMap x) 0) := by
  cases k
  · have h := roundPrototypeShell_I_cap_one x hr hx
    simpa [roundPrototypeReflection,iReflectionHomeomorph,iBlockReflection,joinCrossHeight] using h
  · exact roundPrototypeShell_L_cap_one x hr hx

 def roundExitCapPreimage (k : Bool) (p : UnitSpace)
    (hg : crossGauge (crossCoordinates (roundPrototypeReflection k p))∈Icc (3/7 : ℝ) 3) : roundAnnulusCylinder :=
    let w := roundEntryCapPreimage (roundPrototypeReflection k p) hg
    roundSolidCapAnnulus (crossCoordinates (w : UnitSpace)) w.property.1.1 w.property.1.2 true

 theorem roundExitCapPreimage_height (k : Bool) (p : UnitSpace)
    (hg : crossGauge (crossCoordinates (roundPrototypeReflection k p))∈Icc (3/7 : ℝ) 3) :
    (roundExitCapPreimage k p hg : UnitSpace) 2=1 := rfl

 theorem roundExitCapPreimage_shell (k : Bool) (p : UnitSpace)
    (hg : crossGauge (crossCoordinates (roundPrototypeReflection k p))∈Icc (3/7 : ℝ) 3) :
    roundPrototypeShell k (roundExitCapPreimage k p hg)=roundExitProjection k p := by
  let w := roundEntryCapPreimage (roundPrototypeReflection k p) hg
  change roundPrototypeShell k (roundSolidCapAnnulus (crossCoordinates (w : UnitSpace)) w.property.1.1 w.property.1.2 true)=_
  rw [roundPrototypeShell_cap_one_reflected]
  apply congrArg (roundPrototypeReflection k)
  have h := roundEntryCapPreimage_marked (roundPrototypeReflection k p) hg
  have hz : (w : UnitSpace) 2=0 := roundEntryCapPreimage_height (roundPrototypeReflection k p) hg
  change joinCrossHeight (markedCrossMap (crossCoordinates (w : UnitSpace))) (7*(w : UnitSpace) 2)=
    roundEntryProjection (roundPrototypeReflection k p) at h
  rwa [hz,mul_zero] at h

 theorem roundPrototypeShell_exit_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundAnnulusCylinder),
      1-(q : UnitSpace) 2≤(C : ℝ)*curveExit (roundPrototypeCurveKind k) (roundPrototypeShell k q) := by
  obtain ⟨C,hC,hi⟩ := roundPrototypeShell_inverse_uniform
  refine ⟨C,hC,?_⟩
  intro k q
  have hpn : 0≤curveExit (roundPrototypeCurveKind k) (roundPrototypeShell k q) := by
    apply curveExit_nonneg
    simpa only [roundPrototypeCurveKind_parent] using roundPrototypeShell_mem k q
  by_cases hz : curveExit (roundPrototypeCurveKind k) (roundPrototypeShell k q)<(1/2 : ℝ)
  · have hg := roundPrototypeShell_low_exit_gauge k q hz
    let p := roundPrototypeShell k q
    let w := roundExitCapPreimage k p hg
    have hwh : (w : UnitSpace) 2=1 := roundExitCapPreimage_height k p hg
    have hw : roundPrototypeShell k w=roundExitProjection k p := roundExitCapPreimage_shell k p hg
    have hcoord := coordinate_abs_sub_le_dist (q : UnitSpace) (w : UnitSpace) 2
    rw [hwh,abs_of_nonpos (sub_nonpos.mpr q.property.2.2)] at hcoord
    have hs : 1-(q : UnitSpace) 2≤dist (q : UnitSpace) (w : UnitSpace) := by linarith only [hcoord]
    have hb := hi k q w
    rw [hw,roundExitProjection_distance,abs_of_nonneg hpn] at hb
    exact hs.trans hb
  · have hN : (1/2 : ℝ)≤curveExit (roundPrototypeCurveKind k) (roundPrototypeShell k q) := le_of_not_gt hz
    have hCr : (2 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
    have hm := mul_le_mul_of_nonneg_right hCr hpn
    linarith only [hm,hN,q.property.2.1]

 theorem roundSolidLimit_leaf_exit_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖),
      1-(q : UnitSpace) 2≤(C : ℝ)*curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q) := by
  obtain ⟨C,hC,hi⟩ := roundPrototypeShell_exit_uniform
  refine ⟨C,hC,?_⟩
  intro k q hr
  rw [roundSolidLimit_leaf k q hr]
  exact hi k (roundSolidAsAnnulus q hr)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundExitProjection
#print axioms RicciVerification.Grushin.Wu.roundExitProjection_distance
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_cap_one_reflected
#print axioms RicciVerification.Grushin.Wu.roundExitCapPreimage
#print axioms RicciVerification.Grushin.Wu.roundExitCapPreimage_height
#print axioms RicciVerification.Grushin.Wu.roundExitCapPreimage_shell
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_exit_uniform
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_exit_uniform
