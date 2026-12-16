module

public import RicciVerification.GrushinHomeomorphFamilyTotalSpace
public import Mathlib.Topology.Constructions.SumProd

/-! Reindex the last two coordinates in a nested max product. Actual
homeomorphism and inverse equations reuse Mathlib prodAssoc/prodComm/
prodCongr (Johannes Hölzl, Mario Carneiro, Patrick Massot; copyright 2017
Johannes Hölzl, Apache-2.0). Both directions preserve the max metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

 def tripleMiddleSwap : (X×Y)×Z≃ₜ(X×Z)×Y :=
    (Homeomorph.prodAssoc X Y Z).trans
      (((Homeomorph.refl X).prodCongr (Homeomorph.prodComm Y Z)).trans
        (Homeomorph.prodAssoc X Z Y).symm)

 theorem tripleMiddleSwap_apply (p : (X×Y)×Z) :
    tripleMiddleSwap p=((p.1.1,p.2),p.1.2) := rfl

 theorem tripleMiddleSwap_symm_apply (p : (X×Z)×Y) :
    tripleMiddleSwap.symm p=((p.1.1,p.2),p.1.2) := rfl

 theorem tripleMiddleSwap_isometry : Isometry (tripleMiddleSwap (X:=X) (Y:=Y) (Z:=Z)) := by
  apply Isometry.of_dist_eq
  intro p q
  change max (max (dist p.1.1 q.1.1) (dist p.2 q.2)) (dist p.1.2 q.1.2)=
    max (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) (dist p.2 q.2)
  exact max_right_comm _ _ _

 theorem tripleMiddleSwap_symm_isometry : Isometry (tripleMiddleSwap (X:=X) (Y:=Y) (Z:=Z)).symm := by
  apply Isometry.of_dist_eq
  intro p q
  change max (max (dist p.1.1 q.1.1) (dist p.2 q.2)) (dist p.1.2 q.1.2)=
    max (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) (dist p.2 q.2)
  exact max_right_comm _ _ _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.tripleMiddleSwap
#print axioms RicciVerification.Grushin.Wu.tripleMiddleSwap_apply
#print axioms RicciVerification.Grushin.Wu.tripleMiddleSwap_symm_apply
#print axioms RicciVerification.Grushin.Wu.tripleMiddleSwap_isometry
#print axioms RicciVerification.Grushin.Wu.tripleMiddleSwap_symm_isometry
