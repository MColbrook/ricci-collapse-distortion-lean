module

public import RicciVerification.GrushinReflectedTubeFrames

/-! Real coordinate bridges for the actual ORIGINAL tube node frames.
All real transverse inputs are retained; entry/midpoint/exit formulas use
actual original source similarities and bilinear bends. The checked
same-label integer reflection is lifted to those actual maps at all nodes.
Arbitrary real longitudinal parameters and full framed shells remain separate.
Existing source entry/exit coordinate proofs are reused with their original
Wu source attribution; the new midpoint is explicit algebra. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem gridCoord_gridSub (a b : GridPoint) (r : Fin 3) :
    gridCoord (gridSub a b) r=gridCoord a r-gridCoord b r := by
  fin_cases r <;> rfl

 theorem quarterInput_strip_middle (j : Fin 49) (t : Fin 4) (a b : ℝ) :
    quarterInput t (stripToSource j (stripPoint a b ((j.val : ℝ)+1/2)))=
      stripPoint (7*quarterX t a b) (7*quarterY t a b) (7/2) := by
  ext r
  fin_cases t <;> fin_cases r <;>
    norm_num [quarterInput,quarterX,quarterY,stripToSource,stripPoint] <;> ring

 theorem lBend_middle_plane (a b : ℝ) :
    lBend (stripPoint a b (7/2))=stripPoint a b (7/2-b) := by
  ext r
  fin_cases r <;> norm_num [lBend,stripPoint,bendY,bendZ] <;> ring

 theorem iNodeNormal_entry (j : Fin 49) (k : Fin 2) :
    iNodeNormal j 0 k=twistedEntryAxis iCoreVertices j (iChildTwist j) k := by
  by_cases hs : UnitStraight iCoreVertices j <;> simp [iNodeNormal,twistedEntryAxis,hs]

 theorem iNodeNormal_middle (j : Fin 49) (k : Fin 2) :
    iNodeNormal j 1 k=quarterFrame (unitAxis iCoreVertices j 0)
      (if UnitStraight iCoreVertices j then unitAxis iCoreVertices j 1
       else gridSub (unitAxis iCoreVertices j 1) (unitAxis iCoreVertices j 2)) (iChildTwist j) k := by
  by_cases hs : UnitStraight iCoreVertices j <;> simp [iNodeNormal,hs]

 theorem iNodeNormal_exit (j : Fin 49) (k : Fin 2) :
    iNodeNormal j 2 k=twistedExitAxis iCoreVertices j (iChildTwist j) k := by
  by_cases hs : UnitStraight iCoreVertices j <;> simp [iNodeNormal,twistedExitAxis,hs]

 theorem iStripMap_middle_coordinate (j : Fin 49) (a b : ℝ) (r : Fin 3) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+1/2)) r=corePoint (unitPoint iCoreVertices j 1) r+
      a*(gridCoord (iNodeNormal j 1 0) r : ℝ)+b*(gridCoord (iNodeNormal j 1 1) r : ℝ) := by
  unfold iStripMap
  rw [quarterInput_strip_middle]
  split_ifs with hs
  · rw [iChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (iChildMap_middle j)
    rw [iChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis iCoreVertices j 0) (unitAxis iCoreVertices j 1) (iChildTwist j) a b r
    simp only [iNodeNormal_middle,hs,ite_true]
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]
  · rw [lBend_middle_plane,iChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (iChildMap_middle j)
    rw [iChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis iCoreVertices j 0)
      (gridSub (unitAxis iCoreVertices j 1) (unitAxis iCoreVertices j 2)) (iChildTwist j) a b r
    simp only [iNodeNormal_middle,hs,ite_false]
    simp only [gridCoord_gridSub,Int.cast_sub] at hf
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]

/-- Uniform real formula at all three source nodes, for ALL real transverse inputs. -/
theorem iStripMap_node_coordinate (j : Fin 49) (h : Fin 3) (a b : ℝ) (r : Fin 3) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+(h.val : ℝ)/2)) r=
      corePoint (unitPoint iCoreVertices j h) r+
        a*(gridCoord (iNodeNormal j h 0) r : ℝ)+b*(gridCoord (iNodeNormal j h 1) r : ℝ) := by
  fin_cases h <;> dsimp only
  · simp only [Nat.cast_zero,zero_div,add_zero]
    change iStripMap j (stripPoint a b (j.val : ℝ)) r=
      corePoint (unitPoint iCoreVertices j 0) r+
        a*(gridCoord (iNodeNormal j 0 0) r : ℝ)+b*(gridCoord (iNodeNormal j 0 1) r : ℝ)
    rw [iNodeNormal_entry,iNodeNormal_entry]
    exact iStripMap_entry_coordinate j a b r
  · simp only [Nat.cast_one]
    change iStripMap j (stripPoint a b ((j.val : ℝ)+(1 : ℝ)/2)) r=
      corePoint (unitPoint iCoreVertices j 1) r+
        a*(gridCoord (iNodeNormal j 1 0) r : ℝ)+b*(gridCoord (iNodeNormal j 1 1) r : ℝ)
    exact iStripMap_middle_coordinate j a b r
  · change iStripMap j (stripPoint a b ((j.val : ℝ)+(2 : ℝ)/2)) r=
      corePoint (unitPoint iCoreVertices j 2) r+
        a*(gridCoord (iNodeNormal j 2 0) r : ℝ)+b*(gridCoord (iNodeNormal j 2 1) r : ℝ)
    rw [show (2 : ℝ)/2=1 by norm_num,iNodeNormal_exit,iNodeNormal_exit]
    exact iStripMap_exit_coordinate j a b r

 theorem iBlockReflection_coordinate (q : UnitSpace) (r : Fin 3) :
    iBlockReflection q r=if r=2 then 7-q r else q r := by
  fin_cases r <;> rfl

/-- Actual SAME transverse labels survive reflection at every node. This
is not merely an unlabelled set reflection or a frame endpoint heuristic. -/
theorem iStripMap_node_reflection (j : Fin 49) (h : Fin 3) (a b : ℝ) :
    iStripMap (reverseUnit j)
      (stripPoint a b (((reverseUnit j).val : ℝ)+((reverseNode h).val : ℝ)/2))=
      iBlockReflection (iStripMap j (stripPoint a b ((j.val : ℝ)+(h.val : ℝ)/2))) := by
  ext r
  rw [iBlockReflection_coordinate]
  simp only [iStripMap_node_coordinate,source_i_reflected_node_points,source_i_reflected_node_normals]
  fin_cases r <;> norm_num [corePoint,gridCoord,reflectICore,reflectIVector] <;> push_cast <;> ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.gridCoord_gridSub
#print axioms RicciVerification.Grushin.Wu.quarterInput_strip_middle
#print axioms RicciVerification.Grushin.Wu.lBend_middle_plane
#print axioms RicciVerification.Grushin.Wu.iNodeNormal_entry
#print axioms RicciVerification.Grushin.Wu.iNodeNormal_middle
#print axioms RicciVerification.Grushin.Wu.iNodeNormal_exit
#print axioms RicciVerification.Grushin.Wu.iStripMap_middle_coordinate
#print axioms RicciVerification.Grushin.Wu.iStripMap_node_coordinate
#print axioms RicciVerification.Grushin.Wu.iBlockReflection_coordinate
#print axioms RicciVerification.Grushin.Wu.iStripMap_node_reflection
