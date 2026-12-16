module

public import RicciVerification.GrushinStripMaps

/-! Exact half-cell affine dependence of the ORIGINAL physical strip map
on its longitudinal parameter, for ALL real transverse inputs. The original
bend is bilinear jointly, but affine in height on each of its two halves
when transverse inputs are fixed. No endpoint-only interpolation assumption
or numerical sample is used. This supplies later universal reflection and
labelled-fibre arguments, not an asserted framed shell. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem quarterInput_strip_parameter (j : Fin 49) (k : Fin 4) (a b s : ℝ) :
    quarterInput k (stripToSource j (stripPoint a b ((j.val : ℝ)+s)))=
      stripPoint (7*quarterX k a b) (7*quarterY k a b) (7*s) := by
  ext r
  fin_cases k <;> fin_cases r <;>
    norm_num [quarterInput,quarterX,quarterY,stripToSource,stripPoint] <;> ring

 theorem iStripMap_parameter_formula (j : Fin 49) (a b s : ℝ) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+s))=
      iChildMap j (if UnitStraight iCoreVertices j then
        stripPoint (7*quarterX (iChildTwist j) a b) (7*quarterY (iChildTwist j) a b) (7*s)
       else lBend (stripPoint (7*quarterX (iChildTwist j) a b) (7*quarterY (iChildTwist j) a b) (7*s))) := by
  unfold iStripMap
  rw [quarterInput_strip_parameter]

 theorem lBend_lower_affine (u a t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    lBend (stripPoint u a ((7/2)*t))=
      (1-t) • lBend (stripPoint u a 0)+t • lBend (stripPoint u a (7/2)) := by
  have hm : max ((7/2)*t-7/2) 0=0 := max_eq_right (by linarith)
  have hn : min ((7/2)*t) (7/2)=(7/2)*t := min_eq_left (by linarith)
  ext r
  fin_cases r <;> norm_num [lBend,stripPoint,bendY,bendZ,hm,hn] <;> ring <;> simp

 theorem lBend_upper_affine (u a t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    lBend (stripPoint u a ((7/2)*(1+t)))=
      (1-t) • lBend (stripPoint u a (7/2))+t • lBend (stripPoint u a 7) := by
  have hm : max ((7/2)*(1+t)-7/2) 0=(7/2)*(1+t)-7/2 := max_eq_left (by linarith)
  have hn : min ((7/2)*(1+t)) (7/2)=7/2 := min_eq_right (by linarith)
  ext r
  fin_cases r <;> norm_num [lBend,stripPoint,bendY,bendZ,hm,hn] <;> ring

 theorem iChildMap_affine_mixture (j : Fin 49) (t : ℝ) (p q : UnitSpace) :
    iChildMap j ((1-t) • p+t • q)=(1-t) • iChildMap j p+t • iChildMap j q := by
  ext r
  simp only [iChildMap_coordinate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_three]
  ring

 theorem iStripMap_lower_half_affine (j : Fin 49) (a b t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+t/2))=
      (1-t) • iStripMap j (stripPoint a b ((j.val : ℝ)+0))+
        t • iStripMap j (stripPoint a b ((j.val : ℝ)+1/2)) := by
  rw [iStripMap_parameter_formula j a b (t/2),iStripMap_parameter_formula j a b 0,
    iStripMap_parameter_formula j a b (1/2)]
  simp only [show (7 : ℝ)*(t/2)=(7/2)*t by ring,show (7 : ℝ)*0=0 by ring,
    show (7 : ℝ)*(1/2)=7/2 by norm_num]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [hs,ite_true]
    rw [←iChildMap_affine_mixture]
    apply congrArg (iChildMap j)
    ext r
    fin_cases r <;> norm_num [stripPoint] <;> ring
  · simp only [hs,ite_false]
    rw [lBend_lower_affine _ _ _ ht0 ht1,iChildMap_affine_mixture]

 theorem iStripMap_upper_half_affine (j : Fin 49) (a b t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+(1+t)/2))=
      (1-t) • iStripMap j (stripPoint a b ((j.val : ℝ)+1/2))+
        t • iStripMap j (stripPoint a b ((j.val : ℝ)+1)) := by
  rw [iStripMap_parameter_formula j a b ((1+t)/2),iStripMap_parameter_formula j a b (1/2),
    iStripMap_parameter_formula j a b 1]
  simp only [show (7 : ℝ)*((1+t)/2)=(7/2)*(1+t) by ring,
    show (7 : ℝ)*(1/2)=7/2 by norm_num,mul_one]
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [hs,ite_true]
    rw [←iChildMap_affine_mixture]
    apply congrArg (iChildMap j)
    ext r
    fin_cases r <;> norm_num [stripPoint] <;> ring
  · simp only [hs,ite_false]
    rw [lBend_upper_affine _ _ _ ht0 ht1,iChildMap_affine_mixture]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterInput_strip_parameter
#print axioms RicciVerification.Grushin.Wu.iStripMap_parameter_formula
#print axioms RicciVerification.Grushin.Wu.lBend_lower_affine
#print axioms RicciVerification.Grushin.Wu.lBend_upper_affine
#print axioms RicciVerification.Grushin.Wu.iChildMap_affine_mixture
#print axioms RicciVerification.Grushin.Wu.iStripMap_lower_half_affine
#print axioms RicciVerification.Grushin.Wu.iStripMap_upper_half_affine
