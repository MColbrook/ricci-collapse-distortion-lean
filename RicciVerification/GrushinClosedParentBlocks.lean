module

public import RicciVerification.GrushinClosedParentClosure
public import RicciVerification.GrushinParentFaces

/-! Closedness of the literal printed parent blocks and the actual
point-preserving isometries between their relative and ambient closed
complements. These statements do not replace the original tube sets. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iBlock_isClosed : IsClosed iBlock := by
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

 theorem lBlock_isClosed : IsClosed lBlock := by
  exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))).union
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))))

 def iParentClosedShellConversion :
    closure ((Subtype.val : iBlock → UnitSpace) ⁻¹' (iBlock\iThickCore))≃ₜclosure (iBlock\iThickCore) :=
    closedParentClosureHomeomorph iBlock_isClosed (fun _ h => h.1)

 def lParentClosedShellConversion :
    closure ((Subtype.val : lBlock → UnitSpace) ⁻¹' (lBlock\lThickCore))≃ₜclosure (lBlock\lThickCore) :=
    closedParentClosureHomeomorph lBlock_isClosed (fun _ h => h.1)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iBlock_isClosed
#print axioms RicciVerification.Grushin.Wu.lBlock_isClosed
#print axioms RicciVerification.Grushin.Wu.iParentClosedShellConversion
#print axioms RicciVerification.Grushin.Wu.lParentClosedShellConversion
