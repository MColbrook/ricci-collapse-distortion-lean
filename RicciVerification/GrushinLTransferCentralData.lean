module

public import RicciVerification.GrushinLTubeNodeCoordinates
public import RicciVerification.GrushinLTransferCertificates

/-! Ordinary kernel-decide certificates for the ORIGINAL central child24.
The real box inequalities and full real marked-transfer identities are
separate bridges; finite node/normal data are not treated as those conclusions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem source_i_central_child_box :
    ∀(a : Fin 2)(r : Fin 3),
      (iChildBox 24 a).lower r=(![-20,-6,42] : Fin 3 → ℤ) r ∧
      (iChildBox 24 a).upper r=(![-8,6,56] : Fin 3 → ℤ) r := by decide

 theorem source_central_entry_points :
    unitPoint iCoreVertices 24 0=(-2,0,6) ∧ unitPoint iCoreVertices 24 1=(-2,0,7) ∧
      unitPoint lCoreVertices 24 0=(-2,0,6) ∧ unitPoint lCoreVertices 24 1=(-2,0,7) := by decide

 theorem source_i_central_node_normals :
    ∀(h : Fin 3)(k : Fin 2),iNodeNormal 24 h k=iNodeNormal 24 0 k ∧
      (iNodeNormal 24 h k).2.2=0 := by decide

 theorem source_l_central_node_normals :
    ∀k : Fin 2,lNodeNormal 24 0 k=iNodeNormal 24 0 k ∧
      (lNodeNormal 24 1 k).1=(iNodeNormal 24 0 k).1 ∧
      (lNodeNormal 24 1 k).2.1=(iNodeNormal 24 0 k).2.1 ∧
      (lNodeNormal 24 1 k).2.2=-(iNodeNormal 24 0 k).2.1 := by decide

 theorem source_central_child_kinds :
    UnitStraight iCoreVertices 24 ∧ ¬UnitStraight lCoreVertices 24 := by decide

 theorem source_i_child_collar_containment :
    ∀(j : Fin 49)(a : Fin 2)(r : Fin 3),
      (iCollarBox j a).lower r≤4*(iChildBox j a).lower r ∧
      4*(iChildBox j a).upper r≤(iCollarBox j a).upper r := by decide

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_central_child_box
#print axioms RicciVerification.Grushin.Wu.source_central_entry_points
#print axioms RicciVerification.Grushin.Wu.source_i_central_node_normals
#print axioms RicciVerification.Grushin.Wu.source_l_central_node_normals
#print axioms RicciVerification.Grushin.Wu.source_central_child_kinds
#print axioms RicciVerification.Grushin.Wu.source_i_child_collar_containment
