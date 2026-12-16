module

public import RicciVerification.GrushinExitFaces
public import RicciVerification.GrushinChainGlue

/-! Genuine homeomorphisms from Q_I to the entire literal 49-child unions.
This proves the finite source cube property using explicit child maps and
whole-face certificates. A tube-annulus extension and infinite Grushin
embedding are separate later obligations, not assumptions of this result. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

theorem eq_stripPoint_of_third (q : UnitSpace) (t : ℝ) (ht : q 2=t) :
    q=stripPoint (q 0) (q 1) t := by
  ext r
  fin_cases r
  · rfl
  · rfl
  · exact ht

/-- The fully instantiated concrete source I child system. -/
def iClosedStripSystem : ClosedStripSystem where
  target := iChildBlock
  piece := iStripPieceHomeomorph
  ambientMap := iStripMap
  piece_eq := iStripPieceHomeomorph_apply
  continuous_map := continuous_iStripMap
  seam j q hq := by
    rw [eq_stripPoint_of_third q _ hq]
    exact iStripMap_whole_seam j (q 0) (q 1)
  separated := iChildBlock_nonadjacent_disjoint
  exit j q hq hy := by
    have hl : iStripMap j.castSucc q∈iChildBlock j.castSucc := by
      rw [←iStripPieceHomeomorph_apply j.castSucc ⟨q,hq⟩]
      exact (iStripPieceHomeomorph j.castSucc ⟨q,hq⟩).property
    have hf : iStripMap j.castSucc q∈scaledIntegerBox 14 (unitFaceBox iCoreVertices j.castSucc) := by
      rw [←iChildBlock_adjacent_inter j]
      exact ⟨hl,hy⟩
    simpa only [Fin.val_castSucc] using iStripMap_exit_face j.castSucc hq hf

/-- The whole physical core is the union of the actual source child-block images. -/
def iThickCore : Set UnitSpace := ⋃j : Fin 49,iChildBlock j

/-- Actual source cube homeomorphism, with all closed faces included. -/
def iThickCoreHomeomorph : iBlock≃ₜiThickCore :=
  cylinderBlockHomeomorph.symm.trans iClosedStripSystem.gluedHomeomorph

/-- The whole-union map restricts exactly to every actual local strip map. -/
theorem iClosedStripSystem_glued_apply (j : Fin 49) (q : parameterCylinder)
    (hq : (q : UnitSpace)∈parameterStrip j) :
    (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=iStripMap j q := by
  exact iClosedStripSystem.gluedMap_apply j q hq

/-- The fully instantiated concrete source L child system. -/
def lClosedStripSystem : ClosedStripSystem where
  target := lChildBlock
  piece := lStripPieceHomeomorph
  ambientMap := lStripMap
  piece_eq := lStripPieceHomeomorph_apply
  continuous_map := continuous_lStripMap
  seam j q hq := by
    rw [eq_stripPoint_of_third q _ hq]
    exact lStripMap_whole_seam j (q 0) (q 1)
  separated := lChildBlock_nonadjacent_disjoint
  exit j q hq hy := by
    have hl : lStripMap j.castSucc q∈lChildBlock j.castSucc := by
      rw [←lStripPieceHomeomorph_apply j.castSucc ⟨q,hq⟩]
      exact (lStripPieceHomeomorph j.castSucc ⟨q,hq⟩).property
    have hf : lStripMap j.castSucc q∈scaledIntegerBox 14 (unitFaceBox lCoreVertices j.castSucc) := by
      rw [←lChildBlock_adjacent_inter j]
      exact ⟨hl,hy⟩
    simpa only [Fin.val_castSucc] using lStripMap_exit_face j.castSucc hq hf

/-- The whole physical core is the union of the actual source child-block images. -/
def lThickCore : Set UnitSpace := ⋃j : Fin 49,lChildBlock j

/-- Actual source cube homeomorphism, with all closed faces included. -/
def lThickCoreHomeomorph : iBlock≃ₜlThickCore :=
  cylinderBlockHomeomorph.symm.trans lClosedStripSystem.gluedHomeomorph

/-- The whole-union map restricts exactly to every actual local strip map. -/
theorem lClosedStripSystem_glued_apply (j : Fin 49) (q : parameterCylinder)
    (hq : (q : UnitSpace)∈parameterStrip j) :
    (lClosedStripSystem.gluedHomeomorph q : UnitSpace)=lStripMap j q := by
  exact lClosedStripSystem.gluedMap_apply j q hq

end RicciVerification.Grushin.Wu
end
