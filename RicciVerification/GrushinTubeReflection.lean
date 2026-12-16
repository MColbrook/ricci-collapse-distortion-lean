module

public import RicciVerification.GrushinStripReflection
public import RicciVerification.GrushinLocalHeightParameter

/-! Genuine SAME-LABEL reflection of the ORIGINAL complete glued I tube.
Source parameter height49 reflects to49-t; physical height7 reflects to7-z.
The original transverse labels are unchanged. This is proved for every
closed parameter point, including all seams, using the actual local maps.
It is stronger than unlabelled set symmetry. Quantitative angular-family
and framed-shell consequences remain separate obligations. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def parameterLongitudinalReflection (q : UnitSpace) : UnitSpace :=
  stripPoint (q 0) (q 1) (49-q 2)

 theorem parameterLongitudinalReflection_involution (q : UnitSpace) :
    parameterLongitudinalReflection (parameterLongitudinalReflection q)=q := by
  ext r
  fin_cases r <;> norm_num [parameterLongitudinalReflection,stripPoint] <;> ring

 theorem parameterLongitudinalReflection_mem_cylinder {q : UnitSpace} (hq : q∈parameterCylinder) :
    parameterLongitudinalReflection q∈parameterCylinder := by
  refine ⟨hq.1,hq.2.1,?_,?_⟩
  · change (0 : ℝ)≤49-q 2
    linarith [hq.2.2.2]
  · change 49-q 2≤(49 : ℝ)
    linarith [hq.2.2.1]

 theorem parameterLongitudinalReflection_mem_strip (j : Fin 49) {q : UnitSpace}
    (hq : q∈parameterStrip j) : parameterLongitudinalReflection q∈parameterStrip (reverseUnit j) := by
  refine ⟨hq.1,hq.2.1,?_,?_⟩
  · change ((reverseUnit j).val : ℝ)≤49-q 2
    linarith [hq.2.2.2,reverseUnit_real_add j]
  · change 49-q 2≤((reverseUnit j).val : ℝ)+1
    linarith [hq.2.2.1,reverseUnit_real_add j]

/-- The actual global gluing respects physical reflection with EXACTLY
unchanged transverse parameter labels, at every source point. -/
theorem iClosedStripSystem_glued_reflection (q : parameterCylinder) :
    (iClosedStripSystem.gluedHomeomorph
      ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩ : UnitSpace)=
      iBlockReflection (iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  let q' : parameterCylinder :=
    ⟨parameterLongitudinalReflection q,parameterLongitudinalReflection_mem_cylinder q.property⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property)
  have hj' : (q' : UnitSpace)∈parameterStrip (reverseUnit j) :=
    parameterLongitudinalReflection_mem_strip j hj
  change (iClosedStripSystem.gluedHomeomorph q' : UnitSpace)=_
  rw [iClosedStripSystem_glued_apply (reverseUnit j) q' hj',iClosedStripSystem_glued_apply j q hj]
  have h := iStripMap_reflection j ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)
    hj.2.2.1 hj.2.2.2
  have he : stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)=(q : UnitSpace) :=
    (eq_stripPoint_of_third q _ rfl).symm
  rw [he] at h
  exact h

/-- A subtype implementation whose coe is proved to be the literal spatial reflection. -/
def iTubeReflection (q : iThickCore) : iThickCore :=
  iClosedStripSystem.gluedHomeomorph
    ⟨parameterLongitudinalReflection (iClosedStripSystem.gluedHomeomorph.symm q),
      parameterLongitudinalReflection_mem_cylinder (iClosedStripSystem.gluedHomeomorph.symm q).property⟩

 theorem iTubeReflection_coe (q : iThickCore) :
    (iTubeReflection q : UnitSpace)=iBlockReflection (q : UnitSpace) := by
  unfold iTubeReflection
  rw [iClosedStripSystem_glued_reflection,Homeomorph.apply_symm_apply]

 theorem iOriginalTubeParameter_reflection (q : iThickCore) :
    iOriginalTubeParameter (iTubeReflection q)=49-iOriginalTubeParameter q := by
  unfold iOriginalTubeParameter iTubeReflection
  rw [Homeomorph.symm_apply_apply]
  rfl

 theorem iTubeReflection_involution (q : iThickCore) : iTubeReflection (iTubeReflection q)=q := by
  apply Subtype.ext
  rw [iTubeReflection_coe,iTubeReflection_coe,iBlockReflection_involution]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.parameterLongitudinalReflection_involution
#print axioms RicciVerification.Grushin.Wu.parameterLongitudinalReflection_mem_cylinder
#print axioms RicciVerification.Grushin.Wu.parameterLongitudinalReflection_mem_strip
#print axioms RicciVerification.Grushin.Wu.iClosedStripSystem_glued_reflection
#print axioms RicciVerification.Grushin.Wu.iTubeReflection_coe
#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_reflection
#print axioms RicciVerification.Grushin.Wu.iTubeReflection_involution
