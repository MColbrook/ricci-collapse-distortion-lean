module

public import RicciVerification.GrushinTubeNodeCoordinates
public import RicciVerification.GrushinLTransferCertificates

/-! Universal real-coordinate L tube node formulas and actual affine-point reflection. Existing ROOT-authored I-tube proofs are reused by explicit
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

 theorem lNodeNormal_entry (j : Fin 49) (k : Fin 2) :
    lNodeNormal j 0 k=twistedEntryAxis lCoreVertices j (lChildTwist j) k := by
  by_cases hs : UnitStraight lCoreVertices j <;> simp [lNodeNormal,twistedEntryAxis,hs]

 theorem lNodeNormal_middle (j : Fin 49) (k : Fin 2) :
    lNodeNormal j 1 k=quarterFrame (unitAxis lCoreVertices j 0)
      (if UnitStraight lCoreVertices j then unitAxis lCoreVertices j 1
       else gridSub (unitAxis lCoreVertices j 1) (unitAxis lCoreVertices j 2)) (lChildTwist j) k := by
  by_cases hs : UnitStraight lCoreVertices j <;> simp [lNodeNormal,hs]

 theorem lNodeNormal_exit (j : Fin 49) (k : Fin 2) :
    lNodeNormal j 2 k=twistedExitAxis lCoreVertices j (lChildTwist j) k := by
  by_cases hs : UnitStraight lCoreVertices j <;> simp [lNodeNormal,twistedExitAxis,hs]

 theorem lStripMap_middle_coordinate (j : Fin 49) (a b : ℝ) (r : Fin 3) :
    lStripMap j (stripPoint a b ((j.val : ℝ)+1/2)) r=corePoint (unitPoint lCoreVertices j 1) r+
      a*(gridCoord (lNodeNormal j 1 0) r : ℝ)+b*(gridCoord (lNodeNormal j 1 1) r : ℝ) := by
  unfold lStripMap
  rw [quarterInput_strip_middle]
  split_ifs with hs
  · rw [lChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (lChildMap_middle j)
    rw [lChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis lCoreVertices j 0) (unitAxis lCoreVertices j 1) (lChildTwist j) a b r
    simp only [lNodeNormal_middle,hs,ite_true]
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]
  · rw [lBend_middle_plane,lChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (lChildMap_middle j)
    rw [lChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis lCoreVertices j 0)
      (gridSub (unitAxis lCoreVertices j 1) (unitAxis lCoreVertices j 2)) (lChildTwist j) a b r
    simp only [lNodeNormal_middle,hs,ite_false]
    simp only [gridCoord_gridSub,Int.cast_sub] at hf
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]

/-- Uniform real formula at all three source nodes, for ALL real transverse inputs. -/
theorem lStripMap_node_coordinate (j : Fin 49) (h : Fin 3) (a b : ℝ) (r : Fin 3) :
    lStripMap j (stripPoint a b ((j.val : ℝ)+(h.val : ℝ)/2)) r=
      corePoint (unitPoint lCoreVertices j h) r+
        a*(gridCoord (lNodeNormal j h 0) r : ℝ)+b*(gridCoord (lNodeNormal j h 1) r : ℝ) := by
  fin_cases h <;> dsimp only
  · simp only [Nat.cast_zero,zero_div,add_zero]
    change lStripMap j (stripPoint a b (j.val : ℝ)) r=
      corePoint (unitPoint lCoreVertices j 0) r+
        a*(gridCoord (lNodeNormal j 0 0) r : ℝ)+b*(gridCoord (lNodeNormal j 0 1) r : ℝ)
    rw [lNodeNormal_entry,lNodeNormal_entry]
    exact lStripMap_entry_coordinate j a b r
  · simp only [Nat.cast_one]
    change lStripMap j (stripPoint a b ((j.val : ℝ)+(1 : ℝ)/2)) r=
      corePoint (unitPoint lCoreVertices j 1) r+
        a*(gridCoord (lNodeNormal j 1 0) r : ℝ)+b*(gridCoord (lNodeNormal j 1 1) r : ℝ)
    exact lStripMap_middle_coordinate j a b r
  · change lStripMap j (stripPoint a b ((j.val : ℝ)+(2 : ℝ)/2)) r=
      corePoint (unitPoint lCoreVertices j 2) r+
        a*(gridCoord (lNodeNormal j 2 0) r : ℝ)+b*(gridCoord (lNodeNormal j 2 1) r : ℝ)
    rw [show (2 : ℝ)/2=1 by norm_num,lNodeNormal_exit,lNodeNormal_exit]
    exact lStripMap_exit_coordinate j a b r

 theorem lBlockReflection_coordinate (q : UnitSpace) (r : Fin 3) :
    lBlockReflection q r=if r=0 then q 0 else if r=1 then 7/2-q 2 else 7/2-q 1 := by
  fin_cases r <;> rfl

theorem lStripMap_node_reflection (j : Fin 49) (h : Fin 3) (a b : ℝ) :
    lStripMap (reverseUnit j)
      (stripPoint a b (((reverseUnit j).val : ℝ)+((reverseNode h).val : ℝ)/2))=
      lBlockReflection (lStripMap j (stripPoint a b ((j.val : ℝ)+(h.val : ℝ)/2))) := by
  ext r
  rw [lBlockReflection_coordinate]
  simp only [lStripMap_node_coordinate,source_l_reflected_node_points,source_l_reflected_node_normals]
  fin_cases r <;> norm_num [corePoint,gridCoord,reflectLCore,reflectLVector] <;> push_cast <;> ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lNodeNormal_entry
#print axioms RicciVerification.Grushin.Wu.lNodeNormal_middle
#print axioms RicciVerification.Grushin.Wu.lNodeNormal_exit
#print axioms RicciVerification.Grushin.Wu.lStripMap_middle_coordinate
#print axioms RicciVerification.Grushin.Wu.lStripMap_node_coordinate
#print axioms RicciVerification.Grushin.Wu.lBlockReflection_coordinate
#print axioms RicciVerification.Grushin.Wu.lStripMap_node_reflection
