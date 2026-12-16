module

public import RicciVerification.GrushinRoundSolidChildCaps

/-! Typed actual full solid source children, scale1/49, and overlap
coordinates. These retain both closed longitudinal endpoints and axis.
No child-selection independence or metric embedding is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidSourceChild (j : Fin 49) (q : roundSolidCylinder) : roundSolidCylinder :=
    ⟨roundSourceChildMap j (q : UnitSpace),by
      have h := roundSourceChildMap_solid_bounds j q.property.1 q.property.2
      exact ⟨h.1.trans (by norm_num),h.2⟩⟩

 theorem roundSolidSourceChild_apply (j : Fin 49) (q : roundSolidCylinder) :
    (roundSolidSourceChild j q : UnitSpace)=roundSourceChildMap j (q : UnitSpace) := rfl

 theorem roundSolidSourceChild_cross_norm (j : Fin 49) (q : roundSolidCylinder) :
    ‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖=(1/49 : ℝ)*‖crossCoordinates (q : UnitSpace)‖ := by
  rw [roundSolidSourceChild_apply,roundSourceChildMap_cross,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ)<1/49)]

 theorem roundSolidSourceChild_inner_bound (j : Fin 49) (q : roundSolidCylinder) :
    ‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖≤1/49 :=
    (roundSourceChildMap_solid_bounds j q.property.1 q.property.2).1

 theorem roundSolidSourceChild_injective (j : Fin 49) : Function.Injective (roundSolidSourceChild j) := by
  intro q p he
  have hv := congrArg (fun v : roundSolidCylinder => (v : UnitSpace)) he
  change roundSourceChildMap j (q : UnitSpace)=roundSourceChildMap j (p : UnitSpace) at hv
  have hd := roundSourceChildMap_dist j (q : UnitSpace) (p : UnitSpace)
  rw [hv,dist_self] at hd
  apply Subtype.ext
  apply dist_eq_zero.mp
  linarith only [hd]

 theorem roundSolidSourceChild_overlap_cross (j l : Fin 49) (q p : roundSolidCylinder)
    (he : roundSolidSourceChild j q=roundSolidSourceChild l p) :
    crossCoordinates (q : UnitSpace)=crossCoordinates (p : UnitSpace) := by
  have hc := congrArg (fun v : roundSolidCylinder => crossCoordinates (v : UnitSpace)) he
  change crossCoordinates (roundSourceChildMap j (q : UnitSpace))=
    crossCoordinates (roundSourceChildMap l (p : UnitSpace)) at hc
  rw [roundSourceChildMap_cross,roundSourceChildMap_cross] at hc
  have hh := congrArg (fun v : CrossSpace => (49 : ℝ) • v) hc
  simpa only [smul_smul,show (49 : ℝ)*(1/49)=1 by norm_num,one_smul] using hh

 theorem roundSolidSourceChild_overlap_height (j l : Fin 49) (q p : roundSolidCylinder)
    (he : roundSolidSourceChild j q=roundSolidSourceChild l p) :
    (j.val : ℝ)+(q : UnitSpace) 2=(l.val : ℝ)+(p : UnitSpace) 2 := by
  have hh := congrArg (fun v : roundSolidCylinder => (v : UnitSpace) 2) he
  change ((j.val : ℝ)+(q : UnitSpace) 2)/49=((l.val : ℝ)+(p : UnitSpace) 2)/49 at hh
  linarith only [hh]

 theorem roundSolidCylinder_eq_cap (q : roundSolidCylinder) (top : Bool)
    (hz : (q : UnitSpace) 2=(if top then 1 else 0)) :
    q=roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 top := by
  apply Subtype.ext
  rw [roundSolidCapPoint_apply,← hz]
  exact (joinCrossHeight_crossCoordinates (q : UnitSpace)).symm

 theorem roundSolidSourceChild_preimage (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖≤1/49) :
    roundSolidSourceChild (roundHeightCell (roundSolidLevel q)) (roundSolidChildPreimage q hr)=q := by
  apply Subtype.ext
  exact roundSolidChildPreimage_reconstruct q hr

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_cross_norm
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_inner_bound
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_injective
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_overlap_cross
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_overlap_height
#print axioms RicciVerification.Grushin.Wu.roundSolidCylinder_eq_cap
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_preimage
