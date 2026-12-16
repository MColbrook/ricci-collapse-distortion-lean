module

public import RicciVerification.GrushinBilinearHeightExtension
public import RicciVerification.GrushinPLHeightMonotone
public import RicciVerification.GrushinCoreInverseBounds
public import RicciVerification.GrushinAnnulusCylinder

/-! Actual global local-height suppliers for the ORIGINAL I child chart.
The canonical signed Euclidean similarities and the bounded monotone scalar
extension recover the original longitudinal parameter throughout each child.
The scalar suppliers are Lipschitz and ordered on genuine physical vertical
lines. No different-child directed compatibility or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem iChildMap_apply_permutation (j : Fin 49) (q : UnitSpace) (k : Fin 3) :
    iChildMap j q (iUnitPermutation j k)=corePoint (unitPoint iCoreVertices j 0) (iUnitPermutation j k)+
      (1/7)*(if unitNeg iCoreVertices j k then -q k else q k) := by
  change corePoint (unitPoint iCoreVertices j 0) (iUnitPermutation j k)+
    (1/7)*(signedAxisIsometry (iUnitPermutation j) (unitNeg iCoreVertices j) q (iUnitPermutation j k))=_
  rw [signedAxisIsometry_apply_perm]

 theorem iSimilarity_inverse_coordinate (j : Fin 49) (q : UnitSpace) (k : Fin 3) :
    (iSimilarityHomeomorph j).symm q k=
      if unitNeg iCoreVertices j k then
        -7*(q (iUnitPermutation j k)-corePoint (unitPoint iCoreVertices j 0) (iUnitPermutation j k))
      else 7*(q (iUnitPermutation j k)-corePoint (unitPoint iCoreVertices j 0) (iUnitPermutation j k)) := by
  have h := iChildMap_apply_permutation j ((iSimilarityHomeomorph j).symm q) k
  have he : iChildMap j ((iSimilarityHomeomorph j).symm q)=q :=
    (iSimilarityHomeomorph j).apply_symm_apply q
  rw [he] at h
  cases hn : unitNeg iCoreVertices j k <;> simp [hn] at h ⊢ <;> linarith

 theorem iSimilarity_inverse_dist (j : Fin 49) (q r : UnitSpace) :
    dist ((iSimilarityHomeomorph j).symm q) ((iSimilarityHomeomorph j).symm r)=7*dist q r := by
  have h := iChildMap_dist j ((iSimilarityHomeomorph j).symm q) ((iSimilarityHomeomorph j).symm r)
  have heq : iChildMap j ((iSimilarityHomeomorph j).symm q)=q :=
    (iSimilarityHomeomorph j).apply_symm_apply q
  have her : iChildMap j ((iSimilarityHomeomorph j).symm r)=r :=
    (iSimilarityHomeomorph j).apply_symm_apply r
  rw [heq,her] at h
  linarith

/-- A nonnegative actual vertical axis coefficient makes the corresponding
inverse similarity coordinate nondecreasing on physical vertical lines. -/
theorem iSimilarity_inverse_vertical_mono (j : Fin 49) (k : Fin 3)
    (hdir : 0≤gridCoord (unitAxis iCoreVertices j k) 2)
    {q r : UnitSpace} (hxy : crossCoordinates q=crossCoordinates r) (hz : q 2≤r 2) :
    (iSimilarityHomeomorph j).symm q k≤(iSimilarityHomeomorph j).symm r k := by
  have hq0 : q 0=r 0 := congrArg (fun x : CrossSpace => x 0) hxy
  have hq1 : q 1=r 1 := congrArg (fun x : CrossSpace => x 1) hxy
  by_cases hp : iUnitPermutation j k=2
  · have hc := source_axis_codes.1 j k (2 : Fin 3)
    change gridCoord (unitAxis iCoreVertices j k) 2=
      if iUnitPermutation j k=2 then (if unitNeg iCoreVertices j k then -1 else 1) else 0 at hc
    have hn : unitNeg iCoreVertices j k=false := by
      cases hbool : unitNeg iCoreVertices j k
      · rfl
      · simp [hp,hbool] at hc
        omega
    rw [iSimilarity_inverse_coordinate,iSimilarity_inverse_coordinate]
    simp only [hn,Bool.false_eq_true,ite_false,hp]
    linarith
  · have hcoord : q (iUnitPermutation j k)=r (iUnitPermutation j k) := by
      have hcases : iUnitPermutation j k=0 ∨ iUnitPermutation j k=1 ∨ iUnitPermutation j k=2 := by omega
      rcases hcases with h0 | h1 | h2
      · simpa only [h0] using hq0
      · simpa only [h1] using hq1
      · exact (hp h2).elim
    rw [iSimilarity_inverse_coordinate,iSimilarity_inverse_coordinate,hcoord]

/-- This entire ambient scalar is only a local parameter supplier, not a glued map. -/
def iLocalParameter (j : Fin 49) (q : UnitSpace) : ℝ :=
  (j.val : ℝ)+(if UnitStraight iCoreVertices j then (iSimilarityHomeomorph j).symm q 2 else
    bilinearHeightExtension ((iSimilarityHomeomorph j).symm q 1) ((iSimilarityHomeomorph j).symm q 2))/7

 theorem iLocalParameter_lipschitz (j : Fin 49) : LipschitzWith 21 (iLocalParameter j) := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  have hd := iSimilarity_inverse_dist j q r
  have h1 := coordinate_abs_sub_le_dist ((iSimilarityHomeomorph j).symm q) ((iSimilarityHomeomorph j).symm r) 1
  have h2 := coordinate_abs_sub_le_dist ((iSimilarityHomeomorph j).symm q) ((iSimilarityHomeomorph j).symm r) 2
  rw [Real.dist_eq]
  unfold iLocalParameter
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
    rw [show (j.val : ℝ)+((iSimilarityHomeomorph j).symm q 2)/7-
        ((j.val : ℝ)+((iSimilarityHomeomorph j).symm r 2)/7)=
        (((iSimilarityHomeomorph j).symm q 2)-((iSimilarityHomeomorph j).symm r 2))/7 by ring,
      abs_div,abs_of_pos (by norm_num : (0 : ℝ)<7)]
    norm_num only [NNReal.coe_ofNat]
    rw [hd] at h2
    nlinarith [dist_nonneg (x:=q) (y:=r)]
  · simp only [if_neg h]
    have hb := bilinearHeightExtension_difference dist_nonneg h1 h2
    rw [hd] at hb
    rw [show (j.val : ℝ)+bilinearHeightExtension ((iSimilarityHomeomorph j).symm q 1)
        ((iSimilarityHomeomorph j).symm q 2)/7-
        ((j.val : ℝ)+bilinearHeightExtension ((iSimilarityHomeomorph j).symm r 1)
          ((iSimilarityHomeomorph j).symm r 2)/7)=
        (bilinearHeightExtension ((iSimilarityHomeomorph j).symm q 1) ((iSimilarityHomeomorph j).symm q 2)-
          bilinearHeightExtension ((iSimilarityHomeomorph j).symm r 1) ((iSimilarityHomeomorph j).symm r 2))/7 by ring,
      abs_div,abs_of_pos (by norm_num : (0 : ℝ)<7)]
    norm_num only [NNReal.coe_ofNat]
    nlinarith

 theorem iLocalParameter_vertical_mono (j : Fin 49) {q r : UnitSpace}
    (hxy : crossCoordinates q=crossCoordinates r) (hz : q 2≤r 2) :
    iLocalParameter j q≤ iLocalParameter j r := by
  have h2 := iSimilarity_inverse_vertical_mono j 2 (source_i_height_directions j).1 hxy hz
  unfold iLocalParameter
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
    linarith
  · simp only [if_neg h]
    have h1 := iSimilarity_inverse_vertical_mono j 1 ((source_i_height_directions j).2 h) hxy hz
    have hb := (bilinearHeightExtension_monotone_y ((iSimilarityHomeomorph j).symm q 2) h1).trans
      (bilinearHeightExtension_monotone_z ((iSimilarityHomeomorph j).symm r 1) h2)
    linarith

/-- Exact recovery on the original bilinear physical strip, not a new chart. -/
theorem iLocalParameter_strip (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) :
    iLocalParameter j (iStripMap j q)=q 2 := by
  have hsrc : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hsim (p : UnitSpace) : (iSimilarityHomeomorph j).symm (iChildMap j p)=p :=
    (iSimilarityHomeomorph j).symm_apply_apply p
  unfold iLocalParameter iStripMap
  simp only [hsim]
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
    change (j.val : ℝ)+(7*(q 2-(j.val : ℝ)))/7=q 2
    ring
  · simp only [if_neg h]
    change (j.val : ℝ)+bilinearHeightExtension
      (bendY (quarterInput (iChildTwist j) (stripToSource j q) 1) (quarterInput (iChildTwist j) (stripToSource j q) 2))
      (bendZ (quarterInput (iChildTwist j) (stripToSource j q) 1) (quarterInput (iChildTwist j) (stripToSource j q) 2))/7=q 2
    rw [bilinearHeightExtension_bend hsrc.2.1.1 hsrc.2.1.2 hsrc.2.2.1 hsrc.2.2.2]
    change (j.val : ℝ)+(7*(q 2-(j.val : ℝ)))/7=q 2
    ring

 def iOriginalTubeParameter (q : iThickCore) : ℝ := (iClosedStripSystem.gluedHomeomorph.symm q : UnitSpace) 2

 theorem iOriginalTubeParameter_eq_local (j : Fin 49) (q : iThickCore) (hq : (q : UnitSpace)∈iChildBlock j) :
    iOriginalTubeParameter q=iLocalParameter j q := by
  have hp := iClosedStripSystem.gluedHomeomorph_symm_mem j q hq
  have he := iClosedStripSystem.gluedHomeomorph_symm_evaluation j q hq
  change (iClosedStripSystem.gluedHomeomorph.symm q : UnitSpace) 2=iLocalParameter j q
  change iStripMap j (iClosedStripSystem.gluedHomeomorph.symm q : UnitSpace)=(q : UnitSpace) at he
  exact ((congrArg (iLocalParameter j) he).symm.trans (iLocalParameter_strip j hp)).symm

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iChildMap_apply_permutation
#print axioms RicciVerification.Grushin.Wu.iSimilarity_inverse_coordinate
#print axioms RicciVerification.Grushin.Wu.iSimilarity_inverse_dist
#print axioms RicciVerification.Grushin.Wu.iSimilarity_inverse_vertical_mono
#print axioms RicciVerification.Grushin.Wu.iLocalParameter_lipschitz
#print axioms RicciVerification.Grushin.Wu.iLocalParameter_vertical_mono
#print axioms RicciVerification.Grushin.Wu.iLocalParameter_strip
#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_eq_local
