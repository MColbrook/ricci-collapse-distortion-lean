module

public import RicciVerification.GrushinMixedChildCoordinates

/-! Actual integer faces of the ORIGINAL labelled I tube. Exact endpoint
frame certificates give coordinate errors and mixed physical-height bands;
strict spacing follows from the actual fibre secant. Vertical-tangent
faces have exactly one physical height for their ENTIRE square. All finite
integer data use ordinary kernel decide. No full section classification,
physical interface image, common family kernel or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 def iIntegerFaceChild (k : Fin 50) : Fin 49 := ⟨min k.val 48,by omega⟩
 def iIntegerFaceNode (k : Fin 50) : Fin 3 := if k.val=49 then 2 else 0
 def iIntegerFacePoint (k : Fin 50) : GridPoint := unitPoint iCoreVertices (iIntegerFaceChild k) (iIntegerFaceNode k)
 def iIntegerFaceNormal (k : Fin 50) (a : Fin 2) : GridPoint :=
    iNodeNormal (iIntegerFaceChild k) (iIntegerFaceNode k) a
 def iIntegerFaceTangent (k : Fin 50) : GridPoint := unitAxis iCoreVertices (iIntegerFaceChild k) 2
 def iIntegerFaceMap (k : Fin 50) (a b : ℝ) : UnitSpace :=
    iStripMap (iIntegerFaceChild k) (stripPoint a b (k.val : ℝ))

 theorem source_i_integer_face_coordinate_L1 : ∀(k : Fin 50)(r : Fin 3),
    |gridCoord (iIntegerFaceNormal k 0) r|+|gridCoord (iIntegerFaceNormal k 1) r|≤1 := by decide

 theorem source_i_integer_face_vertical : ∀k : Fin 50,
    (gridCoord (iIntegerFaceTangent k) 2=0 ∨ gridCoord (iIntegerFaceTangent k) 2=1) ∧
    (gridCoord (iIntegerFaceTangent k) 2=1 →
      gridCoord (iIntegerFaceNormal k 0) 2=0 ∧ gridCoord (iIntegerFaceNormal k 1) 2=0) := by decide

 theorem iIntegerFace_node_time (k : Fin 50) :
    (iIntegerFaceChild k).val+(iIntegerFaceNode k).val/2=(k.val : ℝ) := by
  by_cases hk : k.val=49
  · norm_num [iIntegerFaceChild,iIntegerFaceNode,hk]
  · have hm : min k.val 48=k.val := by omega
    simp [iIntegerFaceChild,iIntegerFaceNode,hk,hm]

 theorem iIntegerFace_time_mem (k : Fin 50) :
    (k.val : ℝ)∈Icc ((iIntegerFaceChild k).val : ℝ) ((iIntegerFaceChild k).val+1) := by
  constructor
  · exact_mod_cast (show min k.val 48≤k.val by omega)
  · exact_mod_cast (show k.val≤min k.val 48+1 by omega)

 theorem iIntegerFaceMap_coordinate (k : Fin 50) (a b : ℝ) (r : Fin 3) :
    iIntegerFaceMap k a b r=corePoint (iIntegerFacePoint k) r+
      a*(gridCoord (iIntegerFaceNormal k 0) r : ℝ)+b*(gridCoord (iIntegerFaceNormal k 1) r : ℝ) := by
  calc
    _ = iStripMap (iIntegerFaceChild k)
        (stripPoint a b ((iIntegerFaceChild k).val+(iIntegerFaceNode k).val/2)) r :=
      congrArg (fun t : ℝ => iStripMap (iIntegerFaceChild k) (stripPoint a b t) r) (iIntegerFace_node_time k).symm
    _ = _ := iStripMap_node_coordinate (iIntegerFaceChild k) (iIntegerFaceNode k) a b r

 theorem iIntegerFaceMap_coordinate_error (k : Fin 50) (d : Fin 3) {a b r : ℝ}
    (ha : |a|≤r) (hb : |b|≤r) :
    |iIntegerFaceMap k a b d-corePoint (iIntegerFacePoint k) d|≤r := by
  have hr0 : 0≤r := (abs_nonneg a).trans ha
  have hn : |(gridCoord (iIntegerFaceNormal k 0) d : ℝ)|+|(gridCoord (iIntegerFaceNormal k 1) d : ℝ)|≤1 := by
    exact_mod_cast source_i_integer_face_coordinate_L1 k d
  rw [iIntegerFaceMap_coordinate,
    show corePoint (iIntegerFacePoint k) d+a*(gridCoord (iIntegerFaceNormal k 0) d : ℝ)+
      b*(gridCoord (iIntegerFaceNormal k 1) d : ℝ)-corePoint (iIntegerFacePoint k) d=
      a*(gridCoord (iIntegerFaceNormal k 0) d : ℝ)+b*(gridCoord (iIntegerFaceNormal k 1) d : ℝ) by ring]
  calc
    _ ≤ |a*(gridCoord (iIntegerFaceNormal k 0) d : ℝ)|+|b*(gridCoord (iIntegerFaceNormal k 1) d : ℝ)| := abs_add_le _ _
    _ ≤ r*|(gridCoord (iIntegerFaceNormal k 0) d : ℝ)|+r*|(gridCoord (iIntegerFaceNormal k 1) d : ℝ)| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    _ = r*(|(gridCoord (iIntegerFaceNormal k 0) d : ℝ)|+|(gridCoord (iIntegerFaceNormal k 1) d : ℝ)|) := by ring
    _ ≤ r*1 := mul_le_mul_of_nonneg_left hn hr0
    _ = _ := mul_one r

 def integerZeroParameter (k : Fin 50) : parameterCylinder :=
    ⟨stripPoint 0 0 (k.val : ℝ),by
      change (0 : ℝ)∈Icc (-3/7) (3/7) ∧ (0 : ℝ)∈Icc (-3/7) (3/7) ∧ (k.val : ℝ)∈Icc 0 49
      refine ⟨by norm_num,by norm_num,⟨by positivity,?_⟩⟩
      exact_mod_cast (show k.val≤49 by omega)⟩

 def iIntegerFaceHeight {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (k : Fin 50) : ℝ :=
    iMixedParameterHeight hδ0 hδ1 (integerZeroParameter k)

 theorem iOriginalCore_integer_face (q : parameterCylinder) (k : Fin 50)
    (hq : (q : UnitSpace) 2=(k.val : ℝ)) :
    (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=iIntegerFaceMap k ((q : UnitSpace) 0) ((q : UnitSpace) 1) := by
  have hm : (q : UnitSpace)∈parameterStrip (iIntegerFaceChild k) :=
    ⟨q.property.1,q.property.2.1,by rw [hq];exact iIntegerFace_time_mem k⟩
  rw [iClosedStripSystem_glued_apply (iIntegerFaceChild k) q hm]
  apply congrArg (iStripMap (iIntegerFaceChild k))
  ext d
  fin_cases d
  · rfl
  · rfl
  · exact hq

 theorem iIntegerFaceHeight_error {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k : Fin 50) (hq : (q : UnitSpace) 2=(k.val : ℝ)) {r : ℝ}
    (ha : |(q : UnitSpace) 0|≤r) (hb : |(q : UnitSpace) 1|≤r) :
    |iMixedParameterHeight hδ0 hδ1 q-iIntegerFaceHeight hδ0 hδ1 k|≤(1-δ)*r := by
  let p := integerZeroParameter k
  have hp : (p : UnitSpace) 2=(k.val : ℝ) := rfl
  have hz : iIntegerFaceMap k 0 0 2=corePoint (iIntegerFacePoint k) 2 := by rw [iIntegerFaceMap_coordinate];ring
  have ho : |(iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2-
      (iClosedStripSystem.gluedHomeomorph p : UnitSpace) 2|≤r := by
    rw [iOriginalCore_integer_face q k hq,iOriginalCore_integer_face p k hp]
    change |iIntegerFaceMap k ((q : UnitSpace) 0) ((q : UnitSpace) 1) 2-iIntegerFaceMap k 0 0 2|≤r
    rw [hz]
    exact iIntegerFaceMap_coordinate_error k 2 ha hb
  have he : δ*(q : UnitSpace) 2/7=δ*(p : UnitSpace) 2/7 := by rw [hq,hp]
  change |iMixedParameterHeight hδ0 hδ1 q-iMixedParameterHeight hδ0 hδ1 p|≤(1-δ)*r
  calc
    _ = |(1-δ)*((iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2-
        (iClosedStripSystem.gluedHomeomorph p : UnitSpace) 2)| := by
      rw [iMixedParameterHeight_formula,iMixedParameterHeight_formula,he]
      congr 1
      ring
    _ = (1-δ)*|(iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2-
        (iClosedStripSystem.gluedHomeomorph p : UnitSpace) 2| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0≤1-δ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ho (by linarith)

 theorem iIntegerFaceHeight_secant {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (k l : Fin 50) (hkl : k.val≤l.val) :
    (δ/7)*((l.val : ℝ)-(k.val : ℝ))≤ iIntegerFaceHeight hδ0 hδ1 l-iIntegerFaceHeight hδ0 hδ1 k := by
  exact iMixedParameterHeight_secant hδ0 hδ1 (x:=integerZeroParameter k) (y:=integerZeroParameter l)
    rfl rfl (by change (k.val : ℝ)≤(l.val : ℝ);exact_mod_cast hkl)

 theorem iIntegerFaceHeight_vertical_tangent {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (q : parameterCylinder) (k : Fin 50) (hq : (q : UnitSpace) 2=(k.val : ℝ))
    (hk : gridCoord (iIntegerFaceTangent k) 2=1) :
    iMixedParameterHeight hδ0 hδ1 q=iIntegerFaceHeight hδ0 hδ1 k := by
  have hn := (source_i_integer_face_vertical k).2 hk
  have ho : (iClosedStripSystem.gluedHomeomorph q : UnitSpace) 2=
      (iClosedStripSystem.gluedHomeomorph (integerZeroParameter k) : UnitSpace) 2 := by
    rw [iOriginalCore_integer_face q k hq,iOriginalCore_integer_face (integerZeroParameter k) k rfl,
      iIntegerFaceMap_coordinate,iIntegerFaceMap_coordinate]
    simp only [hn.1,hn.2,Int.cast_zero,mul_zero,add_zero]
  unfold iIntegerFaceHeight
  rw [iMixedParameterHeight_formula,iMixedParameterHeight_formula,ho,hq]
  rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_integer_face_coordinate_L1
#print axioms RicciVerification.Grushin.Wu.source_i_integer_face_vertical
#print axioms RicciVerification.Grushin.Wu.iIntegerFace_node_time
#print axioms RicciVerification.Grushin.Wu.iIntegerFace_time_mem
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceMap_coordinate
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceMap_coordinate_error
#print axioms RicciVerification.Grushin.Wu.iOriginalCore_integer_face
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_error
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_secant
#print axioms RicciVerification.Grushin.Wu.iIntegerFaceHeight_vertical_tangent
