module

public import RicciVerification.GrushinLRelativeShellTransfer

/-! A genuine marked transfer between the LITERAL ambient closures of
original parent-minus-tube sets. Both ambient/relative conversions preserve
points and Euclidean distances. No extension outside the parent is used. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lMarkedParentHomeomorph lParentRelativeShellHomeomorph

 def lOriginalShellTransferHomeomorph : closure (iBlock\iThickCore)≃ₜclosure (lBlock\lThickCore) :=
    iParentClosedShellConversion.symm.trans (lParentRelativeShellHomeomorph.trans lParentClosedShellConversion)

 theorem lOriginalShellTransferHomeomorph_apply (q : closure (iBlock\iThickCore)) :
    (lOriginalShellTransferHomeomorph q : UnitSpace)=
      (lMarkedParentHomeomorph (iParentClosedShellConversion.symm q).val : UnitSpace) := by
  unfold lOriginalShellTransferHomeomorph
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply]
  change ((lParentRelativeShellHomeomorph (iParentClosedShellConversion.symm q)).val : UnitSpace)=_
  rw [lParentRelativeShellHomeomorph_apply]

 theorem lOriginalShellTransferHomeomorph_symm_apply (q : closure (lBlock\lThickCore)) :
    (lOriginalShellTransferHomeomorph.symm q : UnitSpace)=
      (lMarkedParentHomeomorph.symm (lParentClosedShellConversion.symm q).val : UnitSpace) := by
  unfold lOriginalShellTransferHomeomorph
  change ((lParentRelativeShellHomeomorph.symm (lParentClosedShellConversion.symm q)).val : UnitSpace)=_
  rw [lParentRelativeShellHomeomorph_symm_apply]

 theorem lOriginalShellTransferHomeomorph_lipschitz : LipschitzWith 200000 lOriginalShellTransferHomeomorph := by
  have hI : LipschitzWith 1 iParentClosedShellConversion.symm :=
    (closedParentClosureHomeomorph_symm_isometry (A:=iBlock\iThickCore) iBlock_isClosed (fun _ h => h.1)).lipschitzWith
  have hL : LipschitzWith 1 lParentClosedShellConversion :=
    (closedParentClosureHomeomorph_isometry (A:=lBlock\lThickCore) lBlock_isClosed (fun _ h => h.1)).lipschitzWith
  have h := hL.comp (lParentRelativeShellHomeomorph_lipschitz.comp hI)
  unfold lOriginalShellTransferHomeomorph
  change LipschitzWith 200000 (fun q => lParentClosedShellConversion (lParentRelativeShellHomeomorph (iParentClosedShellConversion.symm q)))
  simpa only [one_mul,mul_one,Function.comp_def] using h

 theorem lOriginalShellTransferHomeomorph_inverse_lipschitz :
    LipschitzWith 848000000 lOriginalShellTransferHomeomorph.symm := by
  have hI : LipschitzWith 1 iParentClosedShellConversion :=
    (closedParentClosureHomeomorph_isometry (A:=iBlock\iThickCore) iBlock_isClosed (fun _ h => h.1)).lipschitzWith
  have hL : LipschitzWith 1 lParentClosedShellConversion.symm :=
    (closedParentClosureHomeomorph_symm_isometry (A:=lBlock\lThickCore) lBlock_isClosed (fun _ h => h.1)).lipschitzWith
  have h := hI.comp (lParentRelativeShellHomeomorph_inverse_lipschitz.comp hL)
  unfold lOriginalShellTransferHomeomorph
  change LipschitzWith 848000000 (fun q => iParentClosedShellConversion (lParentRelativeShellHomeomorph.symm (lParentClosedShellConversion.symm q)))
  simpa only [one_mul,mul_one,Function.comp_def] using h

 theorem lOriginalShellTransferHomeomorph_frontier (q : closure (iBlock\iThickCore))
    (hq : (q : UnitSpace)∈frontier iBlock) :
    (lOriginalShellTransferHomeomorph q : UnitSpace)=lBend (q : UnitSpace) := by
  rw [lOriginalShellTransferHomeomorph_apply]
  exact lMarkedParentHomeomorph_frontier (iParentClosedShellConversion.symm q).val hq

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lOriginalShellTransferHomeomorph
#print axioms RicciVerification.Grushin.Wu.lOriginalShellTransferHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.lOriginalShellTransferHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.lOriginalShellTransferHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.lOriginalShellTransferHomeomorph_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.lOriginalShellTransferHomeomorph_frontier
