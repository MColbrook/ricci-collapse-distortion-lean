module

public import RicciVerification.GrushinLTubeNodeCoordinates
public import RicciVerification.GrushinLStripHalfAffine
public import RicciVerification.GrushinStripReflection

/-! Universal real SAME-label reflection of the ORIGINAL L strips, including
all closed half-cell seams. Adapted from the existing ROOT-authored I-strip
proofs, using the actual affine L POINT reflection with translation7/2 and
the actual kernel-checked L node/normal certificates. No vector/point
reflection substitution, sampling or unproved framing premise is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

theorem lBlockReflection_affine_mixture (t : ℝ) (p q : UnitSpace) :
    lBlockReflection ((1-t) • p+t • q)=
      (1-t) • lBlockReflection p+t • lBlockReflection q := by
  ext r
  simp only [lBlockReflection_coordinate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases r <;> norm_num <;> ring

theorem lStripMap_reverse_parameter (j : Fin 49) (a b s : ℝ) (hs0 : 0≤s) (hs1 : s≤1) :
    lStripMap (reverseUnit j) (stripPoint a b (((reverseUnit j).val : ℝ)+(1-s)))=
      lBlockReflection (lStripMap j (stripPoint a b ((j.val : ℝ)+s))) := by
  have hn0 := lStripMap_node_reflection j 0 a b
  have hn1 := lStripMap_node_reflection j 1 a b
  have hn2 := lStripMap_node_reflection j 2 a b
  norm_num [reverseNode] at hn0 hn1 hn2
  by_cases hs : s≤1/2
  · have ho := lStripMap_lower_half_affine j a b (2*s) (by linarith) (by linarith)
    rw [show (2*s)/2=s by ring] at ho
    simp only [add_zero] at ho
    have hr := lStripMap_upper_half_affine (reverseUnit j) a b (1-2*s) (by linarith) (by linarith)
    rw [show (1+(1-2*s))/2=1-s by ring] at hr
    rw [hr,hn1,hn0,ho,lBlockReflection_affine_mixture]
    rw [show 1-(1-2*s)=2*s by ring]
    abel
  · have ho := lStripMap_upper_half_affine j a b (2*s-1) (by linarith) (by linarith)
    rw [show (1+(2*s-1))/2=s by ring] at ho
    have hr := lStripMap_lower_half_affine (reverseUnit j) a b (2-2*s) (by linarith) (by linarith)
    rw [show (2-2*s)/2=1-s by ring] at hr
    simp only [add_zero] at hr
    rw [hr,hn2,hn1,ho,lBlockReflection_affine_mixture]
    rw [show 1-(2-2*s)=2*s-1 by ring,show 1-(2*s-1)=2-2*s by ring]
    abel

/-- Actual global-height notation: the parent parameter has height49,
whereas its physical reflection has height7. Both constants are explicit. -/

theorem lStripMap_reflection (j : Fin 49) (a b s : ℝ)
    (hs0 : (j.val : ℝ)≤s) (hs1 : s≤(j.val : ℝ)+1) :
    lStripMap (reverseUnit j) (stripPoint a b (49-s))=
      lBlockReflection (lStripMap j (stripPoint a b s)) := by
  have h := lStripMap_reverse_parameter j a b (s-(j.val : ℝ)) (by linarith) (by linarith)
  have he0 : ((reverseUnit j).val : ℝ)+(1-(s-(j.val : ℝ)))=49-s := by
    linarith [reverseUnit_real_add j]
  have he1 : (j.val : ℝ)+(s-(j.val : ℝ))=s := by ring
  rw [he0,he1] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lBlockReflection_affine_mixture
#print axioms RicciVerification.Grushin.Wu.lStripMap_reverse_parameter
#print axioms RicciVerification.Grushin.Wu.lStripMap_reflection
