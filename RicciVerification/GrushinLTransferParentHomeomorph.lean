module

public import RicciVerification.GrushinLTransferReparamEquiv
public import RicciVerification.GrushinLBlockBilipschitz

/-! Compose the ACTUAL source reparametrization with the ACTUAL canonical
parent I/L homeomorphism. This gives a genuine bilipschitz bijection of
literal parent blocks, with inherited true Euclidean metrics. Exact tube
markings and parent-boundary agreement are separate proved obligations. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lTransferReparamHomeomorph lBlockHomeomorph

 theorem lBlockHomeomorph_lipschitz : LipschitzWith 8 lBlockHomeomorph := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  change dist (lBlockHomeomorph q : UnitSpace) (lBlockHomeomorph w : UnitSpace)≤(8 : ℝ)*dist (q : UnitSpace) (w : UnitSpace)
  rw [lBlockHomeomorph_apply_coe,lBlockHomeomorph_apply_coe]
  exact lBend_dist_le q.property w.property

 theorem lBlockHomeomorph_inverse_lipschitz : LipschitzWith 212 lBlockHomeomorph.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  change dist (lBlockHomeomorph.symm q : UnitSpace) (lBlockHomeomorph.symm w : UnitSpace)≤(212 : ℝ)*dist (q : UnitSpace) (w : UnitSpace)
  rw [lBlockHomeomorph_symm_apply_coe,lBlockHomeomorph_symm_apply_coe]
  exact lUnbend_dist_le q.property w.property

 def lMarkedParentHomeomorph : iBlock≃ₜlBlock := lTransferReparamHomeomorph.trans lBlockHomeomorph

 theorem lMarkedParentHomeomorph_apply (q : iBlock) :
    (lMarkedParentHomeomorph q : UnitSpace)=lBend (lTransferReparamPoint (q : UnitSpace)) := by
  unfold lMarkedParentHomeomorph
  rw [Homeomorph.trans_apply,lBlockHomeomorph_apply_coe,lTransferReparamHomeomorph_apply]

 theorem lMarkedParentHomeomorph_lipschitz : LipschitzWith 200000 lMarkedParentHomeomorph := by
  unfold lMarkedParentHomeomorph
  change LipschitzWith 200000 (fun q => lBlockHomeomorph (lTransferReparamHomeomorph q))
  simpa only [Function.comp_def,show (8 : NNReal)*25000=200000 by norm_num] using
    lBlockHomeomorph_lipschitz.comp lTransferReparamHomeomorph_lipschitz

 theorem lMarkedParentHomeomorph_inverse_lipschitz : LipschitzWith 848000000 lMarkedParentHomeomorph.symm := by
  unfold lMarkedParentHomeomorph
  change LipschitzWith 848000000 (fun q => lTransferReparamHomeomorph.symm (lBlockHomeomorph.symm q))
  simpa only [Function.comp_def,show (4000000 : NNReal)*212=848000000 by norm_num] using
    lTransferReparamHomeomorph_inverse_lipschitz.comp lBlockHomeomorph_inverse_lipschitz

 theorem lMarkedParentHomeomorph_bilateral_common :
    LipschitzWith 1000000000 lMarkedParentHomeomorph ∧ LipschitzWith 1000000000 lMarkedParentHomeomorph.symm :=
    ⟨lMarkedParentHomeomorph_lipschitz.weaken (by norm_num),lMarkedParentHomeomorph_inverse_lipschitz.weaken (by norm_num)⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lBlockHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.lBlockHomeomorph_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_bilateral_common
