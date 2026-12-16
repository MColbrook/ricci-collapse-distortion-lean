module

public import RicciVerification.GrushinPLStripPieces
public import RicciVerification.GrushinPhysicalAxisGeometry

/-! A genuine new 49-piece homeomorphism onto the entire original I thick core.
The existing kernel-proved closed-strip gluing and geometric box-bridge
bounds are reused. The target is the same literal union, not a replacement
certificate family. The actual original core axis is retained at every
parameter. No enlarged PL collar or physical shell extension is supplied. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def iPLClosedStripSystem : ClosedStripSystem where
  target := iChildBlock
  piece := iPLStripPieceHomeomorph
  ambientMap := iPLStripMap
  piece_eq := iPLStripPieceHomeomorph_apply
  continuous_map := continuous_iPLStripMap
  seam := iPLStripMap_whole_seam
  separated := iChildBlock_nonadjacent_disjoint
  exit j q hq hy := by
    have hl : iPLStripMap j.castSucc q∈iChildBlock j.castSucc := by
      rw [←iPLStripPieceHomeomorph_apply j.castSucc ⟨q,hq⟩]
      exact (iPLStripPieceHomeomorph j.castSucc ⟨q,hq⟩).property
    have hf : iPLStripMap j.castSucc q∈scaledIntegerBox 14 (unitFaceBox iCoreVertices j.castSucc) := by
      rw [←iChildBlock_adjacent_inter j]
      exact ⟨hl,hy⟩
    simpa only [Fin.val_castSucc] using iPLStripMap_exit_face j.castSucc hq hf

/-- The actual closed parameter cylinder maps onto the entire literal child union. -/
def iPLCoreHomeomorph : parameterCylinder≃ₜiThickCore := iPLClosedStripSystem.gluedHomeomorph

 theorem iPLCoreHomeomorph_apply (j : Fin 49) (q : parameterCylinder)
    (hq : (q : UnitSpace)∈parameterStrip j) :
    (iPLCoreHomeomorph q : UnitSpace)=iPLStripMap j q :=
  iPLClosedStripSystem.gluedMap_apply j q hq

 theorem iPLCore_forward_bound (q q' : parameterCylinder) :
    dist (iPLCoreHomeomorph q) (iPLCoreHomeomorph q')≤8*dist q q' := by
  exact iPLClosedStripSystem.forward_global_bound
    (fun j _ _ hq hq' => (iPLStripMap_dist_bounds j hq hq').1) q q'

/-- The conservative global constant includes all different-child pairs and seams. -/
theorem iPLCore_inverse_bound (x y : iThickCore) :
    dist (iPLCoreHomeomorph.symm x) (iPLCoreHomeomorph.symm y)≤1272*dist x y := by
  apply iPLClosedStripSystem.inverse_global_bound iChildBox iChildBlock_eq_boxes
  intro j q q' hq hq'
  have h := (iPLStripMap_dist_bounds j hq hq').2
  change dist q q'≤212*dist (iPLStripMap j q) (iPLStripMap j q')
  nlinarith [dist_nonneg (x:=iPLStripMap j q) (y:=iPLStripMap j q')]

 def iPLThickCoreHomeomorph : iBlock≃ₜiThickCore :=
  cylinderBlockHomeomorph.symm.trans iPLCoreHomeomorph

 theorem iPLThickCoreHomeomorph_bilipschitz (q q' : iBlock) :
    dist (iPLThickCoreHomeomorph q) (iPLThickCoreHomeomorph q')≤8904*dist q q' ∧
      dist q q'≤8904*dist (iPLThickCoreHomeomorph q) (iPLThickCoreHomeomorph q') := by
  let x := cylinderBlockHomeomorph.symm q
  let y := cylinderBlockHomeomorph.symm q'
  have hf := iPLCore_forward_bound x y
  have hxy : dist x y≤7*dist q q' := blockToCylinder_dist_le q q'
  have hi := iPLCore_inverse_bound (iPLCoreHomeomorph x) (iPLCoreHomeomorph y)
  rw [iPLCoreHomeomorph.symm_apply_apply,iPLCoreHomeomorph.symm_apply_apply] at hi
  have hq : dist q q'≤7*dist x y := by
    have h := cylinderToBlock_dist_le (x : UnitSpace) (y : UnitSpace)
    change dist (cylinderBlockHomeomorph x) (cylinderBlockHomeomorph y)≤7*dist x y at h
    simpa only [x,y,cylinderBlockHomeomorph.apply_symm_apply] using h
  change dist (iPLCoreHomeomorph x) (iPLCoreHomeomorph y)≤8904*dist q q' ∧
    dist q q'≤8904*dist (iPLCoreHomeomorph x) (iPLCoreHomeomorph y)
  constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q')]

/-- Exact pointwise equality with the original actual polygonal core parameterization. -/
theorem iPLCoreHomeomorph_axis_eq_original (t : CollarHeight) :
    (iPLCoreHomeomorph (collarAxisParameter t) : UnitSpace)=iPhysicalAxis t := by
  let q := collarAxisParameter t
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property)
  have h0 : (q : UnitSpace) 0=0 := rfl
  have h1 : (q : UnitSpace) 1=0 := rfl
  have hstretch : collarStretch (q : UnitSpace)=(q : UnitSpace) := by
    ext k
    fin_cases k <;> norm_num [q,collarStretch,collarAxisParameter,collarJoin,stripPoint]
  rw [iPLCoreHomeomorph_apply j q hj,iPLStripMap_axis_eq_old j hj h0 h1]
  change iStripMap j q=(iCollarCoreHomeomorph q : UnitSpace)
  rw [iCollarCoreHomeomorph_apply j q hj,hstretch]

 theorem range_iPLCore_axis :
    Set.range (fun t : CollarHeight => (iPLCoreHomeomorph (collarAxisParameter t) : UnitSpace))=iCoreArc := by
  have he : (fun t : CollarHeight => (iPLCoreHomeomorph (collarAxisParameter t) : UnitSpace))=iPhysicalAxis :=
    funext iPLCoreHomeomorph_axis_eq_original
  rw [he,range_iPhysicalAxis]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iPLClosedStripSystem
#print axioms RicciVerification.Grushin.Wu.iPLCoreHomeomorph
#print axioms RicciVerification.Grushin.Wu.iPLCoreHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iPLCore_forward_bound
#print axioms RicciVerification.Grushin.Wu.iPLCore_inverse_bound
#print axioms RicciVerification.Grushin.Wu.iPLThickCoreHomeomorph
#print axioms RicciVerification.Grushin.Wu.iPLThickCoreHomeomorph_bilipschitz
#print axioms RicciVerification.Grushin.Wu.iPLCoreHomeomorph_axis_eq_original
#print axioms RicciVerification.Grushin.Wu.range_iPLCore_axis
