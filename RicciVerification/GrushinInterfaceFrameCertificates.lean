module

public import RicciVerification.GrushinEndpointDisplacement

/-! Actual shared-face tangent and square-frame coefficients for every
original I interface. Existing whole-face twist and endpoint certificates
are reused. New finite integer Gram, signed-square and branch-factor facts
use ordinary kernel decide. Their real-coordinate/image consequences are
separate; no physical paired-interface kernel or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 def gridDotInt (v w : GridPoint) : ℤ := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2
 def iInterfaceTangent (j : Fin 48) : GridPoint := unitAxis iCoreVertices j.succ 2
 def iInterfaceOtherHorizontal (j : Fin 48) : GridPoint := gridCross (0,0,1) (iInterfaceTangent j)
 def iInterfaceNormal (j : Fin 48) (k : Fin 2) : GridPoint := iNodeNormal j.succ 0 k
 def iInterfacePoint (j : Fin 48) : GridPoint := unitPoint iCoreVertices j.succ 0
 def iInterfaceSide (j : Fin 48) (previous : Bool) : Fin 49 := if previous then j.castSucc else j.succ
 def quarterYCode (t : Fin 4) (k : Fin 2) : ℤ := if k=0 then ![0,1,0,-1] t else ![1,0,-1,0] t
 def iInterfaceNormalProjection (j : Fin 48) (k h : Fin 2) : ℤ :=
    if h=0 then gridDotInt (iInterfaceNormal j k) (iInterfaceOtherHorizontal j)
    else gridCoord (iInterfaceNormal j k) 2
 def iInterfaceFactorCode (j : Fin 48) (previous : Bool) (h : Fin 2) : ℤ :=
    if UnitStraight iCoreVertices (iInterfaceSide j previous) then 0 else
      -(∑k : Fin 2,quarterYCode (iChildTwist (iInterfaceSide j previous)) k*iInterfaceNormalProjection j k h)

 theorem quarterY_code_formula (t : Fin 4) (a b : ℝ) :
    quarterY t a b=a*(quarterYCode t 0 : ℝ)+b*(quarterYCode t 1 : ℝ) := by
  fin_cases t <;> norm_num [quarterY,quarterYCode] <;> ring

 theorem source_i_interface_tangent_match : ∀j : Fin 48,
    iChildExitAxis j.castSucc=iInterfaceTangent j := by decide

 theorem iInterfaceNormal_previous (j : Fin 48) (k : Fin 2) :
    iNodeNormal j.castSucc 2 k=iInterfaceNormal j k := by
  change iNodeNormal j.castSucc 2 k=iNodeNormal j.succ 0 k
  rw [iNodeNormal_exit,iNodeNormal_entry]
  exact (source_twisted_child_seams.1 j k).symm

 theorem iInterfacePoint_previous (j : Fin 48) :
    unitPoint iCoreVertices j.castSucc 2=iInterfacePoint j := source_child_endpoint_match.1 j

 theorem source_i_interface_tangent_axis_codes : ∀j : Fin 48,
    (gridCoord (iInterfaceTangent j) 2=0 ∨ gridCoord (iInterfaceTangent j) 2=1) ∧
    (gridCoord (iInterfaceTangent j) 2=0 →
      gridCoord (iInterfaceOtherHorizontal j) 2=0 ∧
      (gridCoord (iInterfaceTangent j) 0)^2+(gridCoord (iInterfaceTangent j) 1)^2=1 ∧
      (gridCoord (iInterfaceOtherHorizontal j) 0)^2+(gridCoord (iInterfaceOtherHorizontal j) 1)^2=1 ∧
      gridDotInt (iInterfaceTangent j) (iInterfaceOtherHorizontal j)=0) := by decide

 theorem source_i_interface_frame_codes : ∀j : Fin 48,gridCoord (iInterfaceTangent j) 2=0 →
    (∀(k : Fin 2)(r : Fin 3),gridCoord (iInterfaceNormal j k) r=
      iInterfaceNormalProjection j k 0*gridCoord (iInterfaceOtherHorizontal j) r+
      iInterfaceNormalProjection j k 1*(if r=2 then 1 else 0)) ∧
    (∀k l : Fin 2,(∑h : Fin 2,iInterfaceNormalProjection j k h*iInterfaceNormalProjection j l h)=if k=l then 1 else 0) ∧
    (∀h l : Fin 2,(∑k : Fin 2,iInterfaceNormalProjection j k h*iInterfaceNormalProjection j k l)=if h=l then 1 else 0) ∧
    (∀k : Fin 2,|iInterfaceNormalProjection j k 0|+|iInterfaceNormalProjection j k 1|=1) ∧
    (∀h : Fin 2,|iInterfaceNormalProjection j 0 h|+|iInterfaceNormalProjection j 1 h|=1) := by decide

 theorem source_i_interface_factor_codes : ∀(j : Fin 48)(previous : Bool)(h : Fin 2),
    gridCoord (iInterfaceTangent j) 2=0 → |iInterfaceFactorCode j previous h|≤1 := by decide

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterY_code_formula
#print axioms RicciVerification.Grushin.Wu.source_i_interface_tangent_match
#print axioms RicciVerification.Grushin.Wu.iInterfaceNormal_previous
#print axioms RicciVerification.Grushin.Wu.iInterfacePoint_previous
#print axioms RicciVerification.Grushin.Wu.source_i_interface_tangent_axis_codes
#print axioms RicciVerification.Grushin.Wu.source_i_interface_frame_codes
#print axioms RicciVerification.Grushin.Wu.source_i_interface_factor_codes
