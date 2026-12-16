module

public import RicciVerification.GrushinLTransferCentralData
public import RicciVerification.GrushinLStripHalfAffine
public import RicciVerification.GrushinCoreTube

/-! Universal real central entry/midpoint formulas, retaining the ORIGINAL
physical X offset-1 through the actual I entry point. Integer normal data
are lifted to real vector identities; they are not used as a substitute
for these all-label formulas. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iCentralStrip_entry_height (a b : ℝ) :
    iStripMap 24 (stripPoint a b 24) 2=3 := by
  have h := iStripMap_node_coordinate (24 : Fin 49) 0 a b 2
  norm_num [source_central_entry_points.1,corePoint,gridCoord,
    (source_i_central_node_normals 0 0).2,(source_i_central_node_normals 0 1).2] at h
  exact h

 theorem iCentralStrip_middle (a b : ℝ) :
    iStripMap 24 (stripPoint a b (49/2))=
      stripPoint (iStripMap 24 (stripPoint a b 24) 0) (iStripMap 24 (stripPoint a b 24) 1) (7/2) := by
  ext r
  have h0 := iStripMap_node_coordinate (24 : Fin 49) 0 a b r
  have h1 := iStripMap_node_coordinate (24 : Fin 49) 1 a b r
  simp only [(source_i_central_node_normals 1 0).1,(source_i_central_node_normals 1 1).1] at h1
  fin_cases r <;>
    norm_num [source_central_entry_points.1,source_central_entry_points.2.1,corePoint,gridCoord,stripPoint,
      (source_i_central_node_normals 0 0).2,(source_i_central_node_normals 0 1).2] at h0 h1 ⊢ <;>
    dsimp only at h0 h1 ⊢ <;>
    first | exact h1.trans h0.symm | nlinarith only [h0,h1]

 theorem lCentralStrip_entry (a b : ℝ) :
    lStripMap 24 (stripPoint a b 24)=iStripMap 24 (stripPoint a b 24) := by
  ext r
  have h0 := iStripMap_node_coordinate (24 : Fin 49) 0 a b r
  have h1 := lStripMap_node_coordinate (24 : Fin 49) 0 a b r
  simp only [(source_l_central_node_normals 0).1,(source_l_central_node_normals 1).1] at h1
  fin_cases r <;>
    norm_num [source_central_entry_points.1,source_central_entry_points.2.2.1,corePoint,gridCoord] at h0 h1 ⊢ <;>
    dsimp only at h0 h1 ⊢ <;>
    first | exact h1.trans h0.symm | nlinarith only [h0,h1]

 theorem lCentralNormal_coordinate (k : Fin 2) (r : Fin 3) :
    gridCoord (lNodeNormal 24 1 k) r=
      if r=0 then gridCoord (iNodeNormal 24 0 k) 0
      else if r=1 then gridCoord (iNodeNormal 24 0 k) 1
      else -gridCoord (iNodeNormal 24 0 k) 1 := by
  fin_cases r
  · exact (source_l_central_node_normals k).2.1
  · exact (source_l_central_node_normals k).2.2.1
  · exact (source_l_central_node_normals k).2.2.2

 theorem lCentralStrip_middle (a b : ℝ) :
    lStripMap 24 (stripPoint a b (49/2))=
      stripPoint (iStripMap 24 (stripPoint a b 24) 0) (iStripMap 24 (stripPoint a b 24) 1)
        (7/2-iStripMap 24 (stripPoint a b 24) 1) := by
  ext r
  have h0 := iStripMap_node_coordinate (24 : Fin 49) 0 a b r
  have hy := iStripMap_node_coordinate (24 : Fin 49) 0 a b 1
  have h1 := lStripMap_node_coordinate (24 : Fin 49) 1 a b r
  rw [lCentralNormal_coordinate 0 r,lCentralNormal_coordinate 1 r] at h1
  fin_cases r <;>
    norm_num [source_central_entry_points.1,source_central_entry_points.2.2.2,corePoint,gridCoord,stripPoint] at h0 hy h1 ⊢ <;>
    dsimp only at h0 hy h1 ⊢ <;>
    push_cast at h1 <;>
    first | exact h1.trans h0.symm | nlinarith only [hy,h1]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iCentralStrip_entry_height
#print axioms RicciVerification.Grushin.Wu.iCentralStrip_middle
#print axioms RicciVerification.Grushin.Wu.lCentralStrip_entry
#print axioms RicciVerification.Grushin.Wu.lCentralNormal_coordinate
#print axioms RicciVerification.Grushin.Wu.lCentralStrip_middle
