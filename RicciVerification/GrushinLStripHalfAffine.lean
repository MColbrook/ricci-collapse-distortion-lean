module

public import RicciVerification.GrushinStripHalfAffine

/-! Universal real half-cell affine identities for the actual ORIGINAL L strips. Existing ROOT-authored I-tube proofs are reused by explicit
adaptation to the ORIGINAL L coordinates and the kernel-checked SAME-label
L node/normal certificates. The original Wu coordinate attribution remains
in ATTRIBUTION.md. No unformalized reflection or framing axiom is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem lStripMap_parameter_formula (j : Fin 49) (a b s : ℝ) :
    lStripMap j (stripPoint a b ((j.val : ℝ)+s))=
      lChildMap j (if UnitStraight lCoreVertices j then
        stripPoint (7*quarterX (lChildTwist j) a b) (7*quarterY (lChildTwist j) a b) (7*s)
       else lBend (stripPoint (7*quarterX (lChildTwist j) a b) (7*quarterY (lChildTwist j) a b) (7*s))) := by
  unfold lStripMap
  rw [quarterInput_strip_parameter]

 theorem lChildMap_affine_mixture (j : Fin 49) (t : ℝ) (p q : UnitSpace) :
    lChildMap j ((1-t) • p+t • q)=(1-t) • lChildMap j p+t • lChildMap j q := by
  ext r
  simp only [lChildMap_coordinate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

 theorem lStripMap_lower_half_affine (j : Fin 49) (a b t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    lStripMap j (stripPoint a b ((j.val : ℝ)+t/2))=
      (1-t) • lStripMap j (stripPoint a b ((j.val : ℝ)+0))+
        t • lStripMap j (stripPoint a b ((j.val : ℝ)+1/2)) := by
  rw [lStripMap_parameter_formula j a b (t/2),lStripMap_parameter_formula j a b 0,
    lStripMap_parameter_formula j a b (1/2)]
  simp only [show (7 : ℝ)*(t/2)=(7/2)*t by ring,show (7 : ℝ)*0=0 by ring,
    show (7 : ℝ)*(1/2)=7/2 by norm_num]
  by_cases hs : UnitStraight lCoreVertices j
  · simp only [hs,ite_true]
    rw [←lChildMap_affine_mixture]
    apply congrArg (lChildMap j)
    ext r
    fin_cases r <;> norm_num [stripPoint] <;> ring
  · simp only [hs,ite_false]
    rw [lBend_lower_affine _ _ _ ht0 ht1,lChildMap_affine_mixture]

 theorem lStripMap_upper_half_affine (j : Fin 49) (a b t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    lStripMap j (stripPoint a b ((j.val : ℝ)+(1+t)/2))=
      (1-t) • lStripMap j (stripPoint a b ((j.val : ℝ)+1/2))+
        t • lStripMap j (stripPoint a b ((j.val : ℝ)+1)) := by
  rw [lStripMap_parameter_formula j a b ((1+t)/2),lStripMap_parameter_formula j a b (1/2),
    lStripMap_parameter_formula j a b 1]
  simp only [show (7 : ℝ)*((1+t)/2)=(7/2)*(1+t) by ring,
    show (7 : ℝ)*(1/2)=7/2 by norm_num,mul_one]
  by_cases hs : UnitStraight lCoreVertices j
  · simp only [hs,ite_true]
    rw [←lChildMap_affine_mixture]
    apply congrArg (lChildMap j)
    ext r
    fin_cases r <;> norm_num [stripPoint] <;> ring
  · simp only [hs,ite_false]
    rw [lBend_upper_affine _ _ _ ht0 ht1,lChildMap_affine_mixture]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lStripMap_parameter_formula
#print axioms RicciVerification.Grushin.Wu.lChildMap_affine_mixture
#print axioms RicciVerification.Grushin.Wu.lStripMap_lower_half_affine
#print axioms RicciVerification.Grushin.Wu.lStripMap_upper_half_affine
