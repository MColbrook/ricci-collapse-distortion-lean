module

public import RicciVerification.GrushinInterfaceMixedHeight
public import RicciVerification.GrushinInterfacePlaneSimilarity
public import RicciVerification.GrushinReferenceLabelSquares
public import RicciVerification.GrushinFaceHeightLocalization
public import RicciVerification.GrushinInterfaceKernel

/-! The ENTIRE actual original-tube horizontal slice near a horizontal-
tangent shared face is exactly the affine image of the proved interface
model. Both global inclusions pay original-cylinder preimages. Actual
face-height localization excludes all other child halves. This is a true
physical set equality, retaining original data, signs and scale. The full
moving-family kernel, marked framing and shell remain separate. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iPhysicalInterfaceJoined (j : Fin 48) (level y b : ℝ) : ℝ :=
    interfaceJoined (7/99) level (iInterfaceFactorCode j true 0 : ℝ) (iInterfaceFactorCode j true 1 : ℝ)
      (iInterfaceFactorCode j false 0 : ℝ) (iInterfaceFactorCode j false 1 : ℝ) y b
 def iPhysicalInterfaceModel (j : Fin 48) (r z : ℝ) : Set (ℝ×ℝ) :=
    referenceInterfaceSection r (7/99) (iChildSectionLevel (99/100) j.succ z)
      (iInterfaceFactorCode j true 0 : ℝ) (iInterfaceFactorCode j true 1 : ℝ)
      (iInterfaceFactorCode j false 0 : ℝ) (iInterfaceFactorCode j false 1 : ℝ)

 theorem iPhysicalInterfaceJoined_of_level (j : Fin 48) (previous : Bool) (level y b t : ℝ)
    (ht : if previous then t≤0 else 0≤t) (he : t+(7/99)*b=level) :
    iPhysicalInterfaceJoined j level y b=
      t*interfaceFactor (iInterfaceFactorCode j previous 0 : ℝ) (iInterfaceFactorCode j previous 1 : ℝ) y b := by
  cases previous
  · change 0≤t at ht
    unfold iPhysicalInterfaceJoined
    rw [interfaceJoined_low (by linarith : (7/99)*b≤level)]
    unfold interfaceBranch
    rw [show level-(7/99)*b=t by linarith]
  · change t≤0 at ht
    unfold iPhysicalInterfaceJoined
    rw [interfaceJoined_high (by linarith : level≤(7/99)*b)]
    unfold interfaceBranch
    rw [show level-(7/99)*b=t by linarith]

 theorem iPhysicalInterface_near_face_height (j : Fin 48) {r z : ℝ}
    (hk : |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r) :
    |z-iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iInterfaceFaceIndex j)|≤(r/7)/100 := by
  rw [iInterface_level_face_offset (δ:=99/100) (by norm_num) (by norm_num) j z,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<49),
    abs_of_pos (by norm_num : (0 : ℝ)<99/100)] at hk
  nlinarith only [hk]

 theorem uncenteredOriginalHorizontalSection_physical_interface {r : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (z : HorizontalLevel) (j : Fin 48) (hj : gridCoord (iInterfaceTangent j) 2=0)
    (hk : |iChildSectionLevel (99/100) j.succ z|≤(7/99)*r) :
    uncenteredOriginalHorizontalSection (r/7) z=
      iInterfacePlaneAffine j '' (referenceBendPlane '' iPhysicalInterfaceModel j r z) := by
  let level : ℝ := iChildSectionLevel (99/100) j.succ z
  let H := iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num)
  change |level|≤(7/99)*r at hk
  have hr3 : r≤3 := by linarith
  ext v
  constructor
  · intro hv
    have hvD := (uncenteredOriginalHorizontalSection_slice_iff (r/7) z v).1 hv
    obtain ⟨q,hq,he⟩ := hvD
    change H (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=joinCrossHeight v z at he
    have hg : iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q=(z : ℝ) :=
      congrArg (fun p : UnitSpace => p 2) he
    have hnear : |iMixedParameterHeight (δ:=99/100) (by norm_num) (by norm_num) q-
        iIntegerFaceHeight (δ:=99/100) (by norm_num) (by norm_num) (iInterfaceFaceIndex j)|≤(r/7)/100 := by
      rw [hg]
      exact iPhysicalInterface_near_face_height j hk
    have hpar := iMixedParameterHeight_near_face_half_99 q (iInterfaceFaceIndex j)
      (by linarith : r/7≤3/7) hq.1 hq.2 hnear
    change |(q : UnitSpace) 2-(j.succ.val : ℝ)|<1/2 at hpar
    let y := iInterfacePhysicalCoordinates j ((q : UnitSpace) 0) ((q : UnitSpace) 1) 0
    let b := iInterfacePhysicalCoordinates j ((q : UnitSpace) 0) ((q : UnitSpace) 1) 1
    let t : ℝ := 7*((q : UnitSpace) 2-(j.succ.val : ℝ))
    have hy : |y|≤r := iInterfacePhysicalCoordinates_bounded j hj hq.1 hq.2 0
    have hb : |b|≤r := iInterfacePhysicalCoordinates_bounded j hj hq.1 hq.2 1
    have hrec : iInterfaceSourcePoint j y b t=(q : UnitSpace) := iInterfaceSourcePoint_reconstruct j hj q
    have htlo : -7/2≤t := by
      change -7/2≤7*((q : UnitSpace) 2-(j.succ.val : ℝ))
      linarith only [(abs_lt.mp hpar).1]
    have hthi : t≤7/2 := by
      change 7*((q : UnitSpace) 2-(j.succ.val : ℝ))≤7/2
      linarith only [(abs_lt.mp hpar).2]
    have hfor (previous : Bool) (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) :
        v∈iInterfacePlaneAffine j '' (referenceBendPlane '' iPhysicalInterfaceModel j r z) := by
      have hm := iInterfaceSourcePoint_mem_strip j hj previous hr3 hy hb ht
      have hqm : (q : UnitSpace)∈parameterStrip (iInterfaceSide j previous) :=
        Eq.mp (congrArg (fun p : UnitSpace => p∈parameterStrip (iInterfaceSide j previous)) hrec) hm
      have hglu : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=
          iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t) :=
        (iClosedStripSystem_glued_apply (iInterfaceSide j previous) q hqm).trans
          (congrArg (iStripMap (iInterfaceSide j previous)) hrec.symm)
      have hSide : H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t))=joinCrossHeight v z :=
        (congrArg H hglu).symm.trans he
      have hlevel : t+(7/99)*b=level :=
        (iInterface_deformed_level_iff_99 j hj previous hr3 hy hb ht z).1 (congrArg (fun p : UnitSpace => p 2) hSide)
      have hsign : if previous then t≤0 else 0≤t := by
        cases previous
        · exact ht.1
        · exact ht.2
      have hJoin := iPhysicalInterfaceJoined_of_level j previous level y b t hsign hlevel
      have hhalf : if previous then -7/2≤t else t≤7/2 := by
        cases previous
        · exact ht.2
        · exact ht.1
      have hCross := congrArg crossCoordinates (iInterface_half_map j hj previous y b t hhalf)
      rw [iInterfaceRawPoint_cross] at hCross
      have hv' : crossCoordinates (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t))=v := by
        have h := congrArg crossCoordinates hSide
        change crossCoordinates (H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)))=
          crossCoordinates (joinCrossHeight v z) at h
        rw [iOriginalHeightHomeomorph_cross,crossCoordinates_joinCrossHeight] at h
        exact h
      refine ⟨referenceBendPlane (iPhysicalInterfaceJoined j level y b,y),?_,?_⟩
      · exact ⟨(iPhysicalInterfaceJoined j level y b,y),⟨y,b,hy,hb,rfl⟩,rfl⟩
      · rw [hJoin]
        exact hCross.symm.trans hv'
    rcases le_total t 0 with ht | ht
    · exact hfor true ⟨htlo,ht⟩
    · exact hfor false ⟨ht,hthi⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨y,b,hy,hb,rfl⟩ := hp
    change iInterfacePlaneAffine j (referenceBendPlane (iPhysicalInterfaceJoined j level y b,y))∈
      uncenteredOriginalHorizontalSection (r/7) z
    let t : ℝ := level-(7/99)*b
    have hμb : |(7/99 : ℝ)*b|≤(7/99)*r := by
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<7/99)]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    have htab : |t|≤2*(7/99)*r := by
      dsimp [t]
      exact (abs_sub _ _).trans (by nlinarith only [hk,hμb])
    have htbound : |t|≤7/2 := htab.trans (by nlinarith only [hr])
    have hfor (previous : Bool) (ht : if previous then t∈Icc (-7/2 : ℝ) 0 else t∈Icc (0 : ℝ) (7/2)) :
        iInterfacePlaneAffine j (referenceBendPlane (iPhysicalInterfaceJoined j level y b,y))∈
          uncenteredOriginalHorizontalSection (r/7) z := by
      have hm := iInterfaceSourcePoint_mem_strip j hj previous hr3 hy hb ht
      let q : parameterCylinder := ⟨iInterfaceSourcePoint j y b t,parameterStrip_subset_cylinder (iInterfaceSide j previous) hm⟩
      have hlabel : q∈horizontalLabelDomain (r/7) :=
        ⟨iInterfaceLabels_bounded j hj hy hb 0,iInterfaceLabels_bounded j hj hy hb 1⟩
      have hglu : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=
          iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t) :=
        iClosedStripSystem_glued_apply (iInterfaceSide j previous) q hm
      have hlevel : t+(7/99)*b=level := by dsimp [t];ring
      have hZ : H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)) 2=(z : ℝ) :=
        (iInterface_deformed_level_iff_99 j hj previous hr3 hy hb ht z).2 hlevel
      have hsign : if previous then t≤0 else 0≤t := by
        cases previous
        · exact ht.1
        · exact ht.2
      have hJoin := iPhysicalInterfaceJoined_of_level j previous level y b t hsign hlevel
      have hhalf : if previous then -7/2≤t else t≤7/2 := by
        cases previous
        · exact ht.2
        · exact ht.1
      have hXY : crossCoordinates (H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)))=
          iInterfacePlaneAffine j (referenceBendPlane (iPhysicalInterfaceJoined j level y b,y)) := by
        rw [iOriginalHeightHomeomorph_cross,iInterface_half_map j hj previous y b t hhalf,
          iInterfaceRawPoint_cross,←hJoin]
      apply (uncenteredOriginalHorizontalSection_slice_iff (r/7) z _).2
      refine ⟨q,hlabel,?_⟩
      change H (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=_
      rw [hglu]
      calc
        _ = joinCrossHeight (crossCoordinates (H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t))))
            (H (iStripMap (iInterfaceSide j previous) (iInterfaceSourcePoint j y b t)) 2) :=
          (joinCrossHeight_crossCoordinates _).symm
        _ = _ := by rw [hXY,hZ]
    rcases le_total t 0 with ht | ht
    · exact hfor true ⟨by linarith only [(abs_le.mp htbound).1],ht⟩
    · exact hfor false ⟨ht,(abs_le.mp htbound).2⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iPhysicalInterfaceJoined_of_level
#print axioms RicciVerification.Grushin.Wu.iPhysicalInterface_near_face_height
#print axioms RicciVerification.Grushin.Wu.uncenteredOriginalHorizontalSection_physical_interface
