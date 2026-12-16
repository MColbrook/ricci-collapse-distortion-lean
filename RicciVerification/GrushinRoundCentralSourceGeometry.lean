module

public import RicciVerification.GrushinRoundSolidAdjacentNormals
public import Mathlib.Logic.Function.Iterate

/-! ACTUAL central source scaling on ALL Euclidean three-space. It is
scale1/49 about(0,0,1/2), with explicit global affine inverse. Its backward
domains will give a two-sided exhaustion, not the one-sided first-child
exhaustion. No target embedding or global metric estimate is asserted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundCentralSource (q : UnitSpace) : UnitSpace := roundSourceChildMap (24 : Fin 49) q

 def roundCentralSourceInverse (q : UnitSpace) : UnitSpace :=
    joinCrossHeight ((49 : ℝ) • crossCoordinates q) (49*q 2-24)

 def roundCentralSourceCenter : UnitSpace := stripPoint 0 0 (1/2)

 theorem roundCentralSource_fixed_center : roundCentralSource roundCentralSourceCenter=roundCentralSourceCenter := by
  ext k
  fin_cases k <;> norm_num [roundCentralSource,roundSourceChildMap,roundCentralSourceCenter,stripPoint,
    joinCrossHeight,crossCoordinates]

 theorem continuous_roundCentralSource : Continuous roundCentralSource := by
  unfold roundCentralSource roundSourceChildMap joinCrossHeight crossCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

 theorem continuous_roundCentralSourceInverse : Continuous roundCentralSourceInverse := by
  unfold roundCentralSourceInverse joinCrossHeight crossCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

 theorem roundCentralSourceInverse_left (q : UnitSpace) : roundCentralSourceInverse (roundCentralSource q)=q := by
  ext k
  fin_cases k <;> norm_num [roundCentralSourceInverse,roundCentralSource,roundSourceChildMap,
    joinCrossHeight,crossCoordinates] <;> ring

 theorem roundCentralSourceInverse_right (q : UnitSpace) : roundCentralSource (roundCentralSourceInverse q)=q := by
  ext k
  fin_cases k <;> norm_num [roundCentralSourceInverse,roundCentralSource,roundSourceChildMap,
    joinCrossHeight,crossCoordinates] <;> ring

 def roundCentralSourceHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun := roundCentralSource
  invFun := roundCentralSourceInverse
  left_inv := roundCentralSourceInverse_left
  right_inv := roundCentralSourceInverse_right
  continuous_toFun := continuous_roundCentralSource
  continuous_invFun := continuous_roundCentralSourceInverse

 theorem roundCentralSource_dist (q p : UnitSpace) :
    dist (roundCentralSource q) (roundCentralSource p)=(1/49 : ℝ)*dist q p :=
    roundSourceChildMap_dist (24 : Fin 49) q p

 theorem roundCentralSource_mapsTo_solid : MapsTo roundCentralSource roundSolidCylinder roundSolidCylinder := by
  intro q hq
  have h := roundSourceChildMap_solid_bounds (24 : Fin 49) hq.1 hq.2
  exact ⟨h.1.trans (by norm_num),h.2⟩

 theorem roundSolidSourceChild_central_apply (q : roundSolidCylinder) :
    (roundSolidSourceChild (24 : Fin 49) q : UnitSpace)=roundCentralSource (q : UnitSpace) := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCentralSource
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceInverse
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceCenter
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_fixed_center
#print axioms RicciVerification.Grushin.Wu.continuous_roundCentralSource
#print axioms RicciVerification.Grushin.Wu.continuous_roundCentralSourceInverse
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceInverse_left
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceInverse_right
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceHomeomorph
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_dist
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_mapsTo_solid
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_central_apply
