module

public import RicciVerification.GrushinRoundCapSeedProfile

/-! An ACTUAL continuous parent-valued initial I/L family with coherent
full caps and the original whole outer marking. Its continuous disk
profile retains the full pi/4 corner rotation. This is initial data for
a separate continuity-preserving refinement proof. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidSeedI (q : roundSolidCylinder) : UnitSpace :=
    joinCrossHeight (roundCapSeedProfile (crossCoordinates (q : UnitSpace))) (7*(q : UnitSpace) 2)

 theorem roundSolidSeedI_mem (q : roundSolidCylinder) : roundSolidSeedI q∈iBlock := by
  have hg : crossGauge (roundCapSeedProfile (crossCoordinates (q : UnitSpace)))≤3 := by
    rw [roundCapSeedProfile_gauge]
    linarith only [q.property.1]
  change max |roundCapSeedProfile (crossCoordinates (q : UnitSpace)) 0|
    |roundCapSeedProfile (crossCoordinates (q : UnitSpace)) 1|≤3 at hg
  have h0 := abs_le.mp ((le_max_left _ _).trans hg)
  have h1 := abs_le.mp ((le_max_right _ _).trans hg)
  change roundCapSeedProfile (crossCoordinates (q : UnitSpace)) 0∈Icc (-3 : ℝ) 3 ∧
    roundCapSeedProfile (crossCoordinates (q : UnitSpace)) 1∈Icc (-3 : ℝ) 3 ∧
    7*(q : UnitSpace) 2∈Icc (0 : ℝ) 7
  refine ⟨h0,h1,?_,?_⟩ <;> linarith only [q.property.2.1,q.property.2.2]

 theorem continuous_roundSolidSeedI : Continuous roundSolidSeedI := by
  have hc : Continuous (fun q : roundSolidCylinder => roundCapSeedProfile (crossCoordinates (q : UnitSpace))) :=
    continuous_roundCapSeedProfile.comp (continuous_crossCoordinates.comp continuous_subtype_val)
  unfold roundSolidSeedI joinCrossHeight
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hc
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hc
  · dsimp
    fun_prop

 def roundSolidSeed : RoundSolidFamily := fun k q => if k then lBend (roundSolidSeedI q) else roundSolidSeedI q

 theorem roundSolidSeed_parents : RoundSolidFamilyInParents roundSolidSeed := by
  intro k q
  cases k
  · exact roundSolidSeedI_mem q
  · exact lBend_mem_lBlock (roundSolidSeedI_mem q)

 theorem continuous_roundSolidSeed (k : Bool) : Continuous (roundSolidSeed k) := by
  cases k
  · exact continuous_roundSolidSeedI
  · exact continuous_lBend.comp continuous_roundSolidSeedI

 theorem roundSolidSeed_I_caps (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidSeed false (roundSolidCapPoint x hx top)=
      joinCrossHeight (roundCapSeedProfile x) (if top then 7 else 0) := by
  change joinCrossHeight (roundCapSeedProfile (crossCoordinates (roundSolidCapPoint x hx top : UnitSpace)))
    (7*(roundSolidCapPoint x hx top : UnitSpace) 2)=_
  rw [roundSolidCapPoint_cross]
  cases top <;> norm_num [roundSolidCapPoint_apply,joinCrossHeight]

 theorem roundSolidSeed_L_caps (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    roundSolidSeed true (roundSolidCapPoint x hx top)=
      lBend (joinCrossHeight (roundCapSeedProfile x) (if top then 7 else 0)) := by
  have h := roundSolidSeed_I_caps x hx top
  change roundSolidSeedI (roundSolidCapPoint x hx top)=_ at h
  change lBend (roundSolidSeedI (roundSolidCapPoint x hx top))=_
  rw [h]

 theorem roundSolidSeed_I_outer (q : roundSolidCylinder) (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidSeed false q=markedStraightAnnulusMap (q : UnitSpace) := by
  change joinCrossHeight (roundCapSeedProfile (crossCoordinates (q : UnitSpace))) (7*(q : UnitSpace) 2)=
    joinCrossHeight (markedCrossMap (crossCoordinates (q : UnitSpace))) (7*(q : UnitSpace) 2)
  rw [roundCapSeedProfile_outer _ hq]

 theorem roundSolidSeed_L_outer (q : roundSolidCylinder) (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    roundSolidSeed true q=lMarkedRoundAnnulusMap (q : UnitSpace) := by
  have h := roundSolidSeed_I_outer q hq
  change roundSolidSeedI q=markedStraightAnnulusMap (q : UnitSpace) at h
  exact congrArg lBend h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidSeedI
#print axioms RicciVerification.Grushin.Wu.roundSolidSeedI_mem
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidSeedI
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed_parents
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidSeed
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed_I_caps
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed_L_caps
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed_I_outer
#print axioms RicciVerification.Grushin.Wu.roundSolidSeed_L_outer
