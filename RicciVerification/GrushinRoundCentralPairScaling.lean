module

public import RicciVerification.GrushinRoundUnboundedExtension

/-! Exact pair scaling for the ACTUAL two-sided central extension.
Source cross norms and distances shrink49 per step. The target inverse
iterations enlarge7 per step, with the original affine translation and
twist retained. Only distances discard translations; maps are not replaced
by scalar multiplication. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundCentralSource_cross_norm (q : UnitSpace) :
    ‖crossCoordinates (roundCentralSource q)‖=(1/49 : ℝ)*‖crossCoordinates q‖ := by
  change ‖crossCoordinates (roundSourceChildMap (24 : Fin 49) q)‖=_
  rw [roundSourceChildMap_cross,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/49)]

 theorem roundCentralSource_iterate_cross_norm (n : ℕ) (q : UnitSpace) :
    ‖crossCoordinates ((roundCentralSource^[n]) q)‖=(1/49 : ℝ)^n*‖crossCoordinates q‖ := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
      rw [Function.iterate_succ_apply',roundCentralSource_cross_norm,ih,pow_succ]
      ring

 theorem roundCentralSource_iterate_pair_dist (n : ℕ) (q p : UnitSpace) :
    dist ((roundCentralSource^[n]) q) ((roundCentralSource^[n]) p)=(1/49 : ℝ)^n*dist q p := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',roundCentralSource_dist,ih,pow_succ]
      ring

 theorem roundCentralTarget_inverse_dist (v w : UnitSpace) :
    dist (roundCentralTarget.symm v) (roundCentralTarget.symm w)=7*dist v w := by
  have h := roundCentralTarget_dist (roundCentralTarget.symm v) (roundCentralTarget.symm w)
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h
  linarith only [h]

 theorem roundCentralTarget_inverse_iterate_pair_dist (n : ℕ) (v w : UnitSpace) :
    dist (((roundCentralTarget.symm : UnitSpace → UnitSpace)^[n]) v)
      (((roundCentralTarget.symm : UnitSpace → UnitSpace)^[n]) w)=(7 : ℝ)^n*dist v w := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',roundCentralTarget_inverse_dist,ih,pow_succ]
      ring

 theorem roundUnboundedMap_scaled_pair_dist (n : ℕ) (q p : UnitSpace)
    (hq : q∈roundCentralClosedDomain n) (hp : p∈roundCentralClosedDomain n) :
    dist (roundUnboundedMap q) (roundUnboundedMap p)=(7 : ℝ)^n*
      dist (roundSolidLimit false ⟨(roundCentralSource^[n]) q,hq⟩)
        (roundSolidLimit false ⟨(roundCentralSource^[n]) p,hp⟩) := by
  rw [roundUnboundedMap_eq_value n q hq,roundUnboundedMap_eq_value n p hp]
  exact roundCentralTarget_inverse_iterate_pair_dist n _ _

 theorem roundCentral_pair_scale_identity (n : ℕ) : (1/49 : ℝ)^n*((7 : ℝ)^n)^2=1 := by
  have h : ((7 : ℝ)^n)^2=(49 : ℝ)^n := by
    rw [←pow_mul,Nat.mul_comm n 2,pow_mul]
    norm_num
  rw [h,←mul_pow]
  norm_num

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCentralSource_cross_norm
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_iterate_cross_norm
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_iterate_pair_dist
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_inverse_dist
#print axioms RicciVerification.Grushin.Wu.roundCentralTarget_inverse_iterate_pair_dist
#print axioms RicciVerification.Grushin.Wu.roundUnboundedMap_scaled_pair_dist
#print axioms RicciVerification.Grushin.Wu.roundCentral_pair_scale_identity
