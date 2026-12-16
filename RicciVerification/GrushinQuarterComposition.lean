module

public import RicciVerification.GrushinQuarterAnnulusAlgebra
public import RicciVerification.GrushinStripHalfAffine

/-! Exact composition of the actual four quarter turns. Full real point
identities, not finite samples, pay combined child twists. No equivariance
of the asymmetric finite I shell is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def quarterCompose (t u : Fin 4) : Fin 4 :=
    ⟨(t.val+u.val)%4,Nat.mod_lt _ (by decide)⟩

 theorem quarterInput_comp (t u : Fin 4) (q : UnitSpace) :
    quarterInput t (quarterInput u q)=quarterInput (quarterCompose t u) q := by
  ext k
  fin_cases t <;> fin_cases u <;> fin_cases k <;>
    norm_num [quarterInput,quarterX,quarterY,quarterCompose] <;> ring

 theorem quarterCompose_comm (t u : Fin 4) : quarterCompose t u=quarterCompose u t := by
  apply Fin.ext
  change (t.val+u.val)%4=(u.val+t.val)%4
  rw [Nat.add_comm]

 theorem quarterInput_stripToSource (t : Fin 4) (j : Fin 49) (q : UnitSpace) :
    quarterInput t (stripToSource j q)=stripToSource j (quarterInput t q) := by
  ext k
  fin_cases t <;> fin_cases k <;> norm_num [quarterInput,quarterX,quarterY,stripToSource] <;> ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterCompose
#print axioms RicciVerification.Grushin.Wu.quarterInput_comp
#print axioms RicciVerification.Grushin.Wu.quarterCompose_comm
#print axioms RicciVerification.Grushin.Wu.quarterInput_stripToSource
