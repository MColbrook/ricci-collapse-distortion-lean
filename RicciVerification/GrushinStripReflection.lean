module

public import RicciVerification.GrushinTubeNodeCoordinates
public import RicciVerification.GrushinStripHalfAffine

/-! Universal same-label reflection of the ORIGINAL physical strip maps.
The ordinary kernel-checked node positions and normal labels are combined
with proved half-cell affine identities. The result holds for ALL real
transverse inputs and every longitudinal input in its complete closed cell.
No sampling, unproved numerical winding, or reflection-only framing heuristic
supports the proof. Global gluing and framed-shell consequences are separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iBlockReflection_affine_mixture (t : ℝ) (p q : UnitSpace) :
    iBlockReflection ((1-t) • p+t • q)=
      (1-t) • iBlockReflection p+t • iBlockReflection q := by
  ext r
  simp only [iBlockReflection_coordinate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases r <;> norm_num <;> ring

 theorem reverseUnit_real_add (j : Fin 49) : ((reverseUnit j).val : ℝ)+(j.val : ℝ)=48 := by
  have hn : (reverseUnit j).val+j.val=48 := by dsimp [reverseUnit];omega
  exact_mod_cast hn

 theorem iStripMap_reverse_parameter (j : Fin 49) (a b s : ℝ) (hs0 : 0≤s) (hs1 : s≤1) :
    iStripMap (reverseUnit j) (stripPoint a b (((reverseUnit j).val : ℝ)+(1-s)))=
      iBlockReflection (iStripMap j (stripPoint a b ((j.val : ℝ)+s))) := by
  have hn0 := iStripMap_node_reflection j 0 a b
  have hn1 := iStripMap_node_reflection j 1 a b
  have hn2 := iStripMap_node_reflection j 2 a b
  norm_num [reverseNode] at hn0 hn1 hn2
  by_cases hs : s≤1/2
  · have ho := iStripMap_lower_half_affine j a b (2*s) (by linarith) (by linarith)
    rw [show (2*s)/2=s by ring] at ho
    simp only [add_zero] at ho
    have hr := iStripMap_upper_half_affine (reverseUnit j) a b (1-2*s) (by linarith) (by linarith)
    rw [show (1+(1-2*s))/2=1-s by ring] at hr
    rw [hr,hn1,hn0,ho,iBlockReflection_affine_mixture]
    rw [show 1-(1-2*s)=2*s by ring]
    abel
  · have ho := iStripMap_upper_half_affine j a b (2*s-1) (by linarith) (by linarith)
    rw [show (1+(2*s-1))/2=s by ring] at ho
    have hr := iStripMap_lower_half_affine (reverseUnit j) a b (2-2*s) (by linarith) (by linarith)
    rw [show (2-2*s)/2=1-s by ring] at hr
    simp only [add_zero] at hr
    rw [hr,hn2,hn1,ho,iBlockReflection_affine_mixture]
    rw [show 1-(2-2*s)=2*s-1 by ring,show 1-(2*s-1)=2-2*s by ring]
    abel

/-- Actual global-height notation: the parent parameter has height49,
whereas its physical reflection has height7. Both constants are explicit. -/
theorem iStripMap_reflection (j : Fin 49) (a b s : ℝ)
    (hs0 : (j.val : ℝ)≤s) (hs1 : s≤(j.val : ℝ)+1) :
    iStripMap (reverseUnit j) (stripPoint a b (49-s))=
      iBlockReflection (iStripMap j (stripPoint a b s)) := by
  have h := iStripMap_reverse_parameter j a b (s-(j.val : ℝ)) (by linarith) (by linarith)
  have he0 : ((reverseUnit j).val : ℝ)+(1-(s-(j.val : ℝ)))=49-s := by
    linarith [reverseUnit_real_add j]
  have he1 : (j.val : ℝ)+(s-(j.val : ℝ))=s := by ring
  rw [he0,he1] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iBlockReflection_affine_mixture
#print axioms RicciVerification.Grushin.Wu.reverseUnit_real_add
#print axioms RicciVerification.Grushin.Wu.iStripMap_reverse_parameter
#print axioms RicciVerification.Grushin.Wu.iStripMap_reflection
