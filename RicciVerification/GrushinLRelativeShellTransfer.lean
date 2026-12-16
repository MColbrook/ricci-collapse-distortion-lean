module

public import RicciVerification.GrushinLTransferCoreImage
public import RicciVerification.GrushinClosedParentBlocks

/-! The ACTUAL parent homeomorphism restricted to the literal closed
complements of the original I and L tubes. The relative closure image is
proved from exact original core markings; no framed extension is assumed.
Both bounds use inherited true Euclidean distances. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lMarkedParentHomeomorph

 def lParentRelativeShellHomeomorph :
    closure ((Subtype.val : iBlock → UnitSpace) ⁻¹' (iBlock\iThickCore))≃ₜ
      closure ((Subtype.val : lBlock → UnitSpace) ⁻¹' (lBlock\lThickCore)) :=
    (lMarkedParentHomeomorph.image (closure ((Subtype.val : iBlock → UnitSpace) ⁻¹' (iBlock\iThickCore)))).trans
      (Homeomorph.setCongr lMarkedParentHomeomorph_complement_closure_image)

 theorem lParentRelativeShellHomeomorph_apply
    (q : closure ((Subtype.val : iBlock → UnitSpace) ⁻¹' (iBlock\iThickCore))) :
    (lParentRelativeShellHomeomorph q).val=lMarkedParentHomeomorph q.val := by
  unfold lParentRelativeShellHomeomorph
  rw [Homeomorph.trans_apply]
  rfl

 theorem lParentRelativeShellHomeomorph_symm_apply
    (q : closure ((Subtype.val : lBlock → UnitSpace) ⁻¹' (lBlock\lThickCore))) :
    (lParentRelativeShellHomeomorph.symm q).val=lMarkedParentHomeomorph.symm q.val := by
  have h := congrArg (fun p : closure ((Subtype.val : lBlock → UnitSpace) ⁻¹' (lBlock\lThickCore)) => p.val)
    (lParentRelativeShellHomeomorph.apply_symm_apply q)
  rw [lParentRelativeShellHomeomorph_apply] at h
  have he := congrArg lMarkedParentHomeomorph.symm h
  rwa [Homeomorph.symm_apply_apply] at he

 theorem lParentRelativeShellHomeomorph_lipschitz : LipschitzWith 200000 lParentRelativeShellHomeomorph := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  change dist (lParentRelativeShellHomeomorph q).val (lParentRelativeShellHomeomorph w).val≤
    (200000 : ℝ)*dist q.val w.val
  rw [lParentRelativeShellHomeomorph_apply,lParentRelativeShellHomeomorph_apply]
  exact lMarkedParentHomeomorph_lipschitz.dist_le_mul q.val w.val

 theorem lParentRelativeShellHomeomorph_inverse_lipschitz :
    LipschitzWith 848000000 lParentRelativeShellHomeomorph.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  change dist (lParentRelativeShellHomeomorph.symm q).val (lParentRelativeShellHomeomorph.symm w).val≤
    (848000000 : ℝ)*dist q.val w.val
  rw [lParentRelativeShellHomeomorph_symm_apply,lParentRelativeShellHomeomorph_symm_apply]
  exact lMarkedParentHomeomorph_inverse_lipschitz.dist_le_mul q.val w.val

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lParentRelativeShellHomeomorph
#print axioms RicciVerification.Grushin.Wu.lParentRelativeShellHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.lParentRelativeShellHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.lParentRelativeShellHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.lParentRelativeShellHomeomorph_inverse_lipschitz
