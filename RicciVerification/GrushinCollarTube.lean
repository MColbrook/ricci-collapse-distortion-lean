module

public import RicciVerification.GrushinCollarExitFaces
public import RicciVerification.GrushinCoreTube

/-! Actual wider tube charts around the complete physical Wu child cores.
The checked closed-strip gluing theorem is instantiated with genuine wider
pieces. The original physical core is identified exactly in these coordinates;
it is not replaced by a chosen neighborhood of its centreline. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def iCollarStripSystem : ClosedStripSystem where
  target := iCollarChild
  piece := iCollarPieceHomeomorph
  ambientMap := iCollarStripMap
  piece_eq := iCollarPieceHomeomorph_apply
  continuous_map := continuous_iCollarStripMap
  seam j q hq := by
    change iStripMap j.castSucc (collarStretch q)=iStripMap j.succ (collarStretch q)
    rw [eq_stripPoint_of_third (collarStretch q) _ hq]
    exact iStripMap_whole_seam j _ _
  separated := iCollarChild_nonadjacent_disjoint
  exit j q hq hy := by
    have hl : iCollarStripMap j.castSucc q∈iCollarChild j.castSucc := by
      rw [←iCollarPieceHomeomorph_apply j.castSucc ⟨q,hq⟩]
      exact (iCollarPieceHomeomorph j.castSucc ⟨q,hq⟩).property
    have hf : iCollarStripMap j.castSucc q∈scaledIntegerBox 56 (collarFaceBox iCoreVertices j.castSucc) := by
      rw [←iCollarChild_adjacent_inter j]
      exact ⟨hl,hy⟩
    simpa only [Fin.val_castSucc] using iCollarStripMap_exit_face j.castSucc hq hf

def lCollarStripSystem : ClosedStripSystem where
  target := lCollarChild
  piece := lCollarPieceHomeomorph
  ambientMap := lCollarStripMap
  piece_eq := lCollarPieceHomeomorph_apply
  continuous_map := continuous_lCollarStripMap
  seam j q hq := by
    change lStripMap j.castSucc (collarStretch q)=lStripMap j.succ (collarStretch q)
    rw [eq_stripPoint_of_third (collarStretch q) _ hq]
    exact lStripMap_whole_seam j _ _
  separated := lCollarChild_nonadjacent_disjoint
  exit j q hq hy := by
    have hl : lCollarStripMap j.castSucc q∈lCollarChild j.castSucc := by
      rw [←lCollarPieceHomeomorph_apply j.castSucc ⟨q,hq⟩]
      exact (lCollarPieceHomeomorph j.castSucc ⟨q,hq⟩).property
    have hf : lCollarStripMap j.castSucc q∈scaledIntegerBox 56 (collarFaceBox lCoreVertices j.castSucc) := by
      rw [←lCollarChild_adjacent_inter j]
      exact ⟨hl,hy⟩
    simpa only [Fin.val_castSucc] using lCollarStripMap_exit_face j.castSucc hq hf

def iCollarCore : Set UnitSpace := ⋃j : Fin 49,iCollarChild j
def lCollarCore : Set UnitSpace := ⋃j : Fin 49,lCollarChild j

def iCollarCoreHomeomorph : parameterCylinder≃ₜiCollarCore := iCollarStripSystem.gluedHomeomorph
def lCollarCoreHomeomorph : parameterCylinder≃ₜlCollarCore := lCollarStripSystem.gluedHomeomorph

theorem iCollarCoreHomeomorph_apply (j : Fin 49) (q : parameterCylinder)
    (hq : (q : UnitSpace)∈parameterStrip j) :
    (iCollarCoreHomeomorph q : UnitSpace)=iStripMap j (collarStretch q) :=
  iCollarStripSystem.gluedMap_apply j q hq

theorem lCollarCoreHomeomorph_apply (j : Fin 49) (q : parameterCylinder)
    (hq : (q : UnitSpace)∈parameterStrip j) :
    (lCollarCoreHomeomorph q : UnitSpace)=lStripMap j (collarStretch q) :=
  lCollarStripSystem.gluedMap_apply j q hq

theorem collarUnstretch_mem_strip (j : Fin 49) {q : UnitSpace} (hq : q∈parameterStrip j) :
    collarUnstretch q∈parameterStrip j := by
  refine ⟨?_,?_,hq.2.2⟩
  · change (24/25)*q 0∈Icc (-3/7 : ℝ) (3/7)
    constructor <;> linarith [hq.1.1,hq.1.2]
  · change (24/25)*q 1∈Icc (-3/7 : ℝ) (3/7)
    constructor <;> linarith [hq.2.1.1,hq.2.1.2]

theorem collarUnstretch_mem_cylinder {q : UnitSpace} (hq : q∈parameterCylinder) :
    collarUnstretch q∈parameterCylinder := by
  refine ⟨?_,?_,hq.2.2⟩
  · change (24/25)*q 0∈Icc (-3/7 : ℝ) (3/7)
    constructor <;> linarith [hq.1.1,hq.1.2]
  · change (24/25)*q 1∈Icc (-3/7 : ℝ) (3/7)
    constructor <;> linarith [hq.2.1.1,hq.2.1.2]

/-- The actual old physical-core map is the restriction of the wider chart. -/
theorem iCollarCoreHomeomorph_unstretch (q : parameterCylinder) :
    (iCollarCoreHomeomorph ⟨collarUnstretch q,collarUnstretch_mem_cylinder q.property⟩ : UnitSpace)=
      (iClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property)
  rw [iCollarCoreHomeomorph_apply j _ (collarUnstretch_mem_strip j hj),
    iClosedStripSystem_glued_apply j q hj]
  rw [show collarStretch (collarUnstretch (q : UnitSpace))=(q : UnitSpace) from
    collarStretchHomeomorph.apply_symm_apply q]

theorem lCollarCoreHomeomorph_unstretch (q : parameterCylinder) :
    (lCollarCoreHomeomorph ⟨collarUnstretch q,collarUnstretch_mem_cylinder q.property⟩ : UnitSpace)=
      (lClosedStripSystem.gluedHomeomorph q : UnitSpace) := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 parameterCylinder_cover (q : UnitSpace)).mpr q.property)
  rw [lCollarCoreHomeomorph_apply j _ (collarUnstretch_mem_strip j hj),
    lClosedStripSystem_glued_apply j q hj]
  rw [show collarStretch (collarUnstretch (q : UnitSpace))=(q : UnitSpace) from
    collarStretchHomeomorph.apply_symm_apply q]

/-- Exact source-coordinate recognition of the whole original physical I core. -/
theorem iCollarCoreHomeomorph_mem_original_iff (q : parameterCylinder) :
    (iCollarCoreHomeomorph q : UnitSpace)∈iThickCore ↔ collarStretch (q : UnitSpace)∈parameterCylinder := by
  constructor
  · intro hq
    obtain ⟨x,hx⟩ := iClosedStripSystem.gluedHomeomorph.surjective ⟨iCollarCoreHomeomorph q,hq⟩
    let x' : parameterCylinder := ⟨collarUnstretch x,collarUnstretch_mem_cylinder x.property⟩
    have he : iCollarCoreHomeomorph x'=iCollarCoreHomeomorph q := by
      apply Subtype.ext
      rw [iCollarCoreHomeomorph_unstretch]
      exact congrArg Subtype.val hx
    have hh := congrArg (fun y : parameterCylinder => collarStretch (y : UnitSpace))
      (iCollarCoreHomeomorph.injective he)
    change collarStretch (collarUnstretch (x : UnitSpace))=collarStretch (q : UnitSpace) at hh
    rw [show collarStretch (collarUnstretch (x : UnitSpace))=(x : UnitSpace) from
      collarStretchHomeomorph.apply_symm_apply x] at hh
    exact hh ▸ x.property
  · intro hq
    let x : parameterCylinder := ⟨collarStretch q,hq⟩
    have he : (⟨collarUnstretch x,collarUnstretch_mem_cylinder x.property⟩ : parameterCylinder)=q := by
      apply Subtype.ext
      exact collarStretchHomeomorph.symm_apply_apply q
    have hh := iCollarCoreHomeomorph_unstretch x
    rw [he] at hh
    rw [hh]
    exact (iClosedStripSystem.gluedHomeomorph x).property

/-- Exact source-coordinate recognition of the whole original physical L core. -/
theorem lCollarCoreHomeomorph_mem_original_iff (q : parameterCylinder) :
    (lCollarCoreHomeomorph q : UnitSpace)∈lThickCore ↔ collarStretch (q : UnitSpace)∈parameterCylinder := by
  constructor
  · intro hq
    obtain ⟨x,hx⟩ := lClosedStripSystem.gluedHomeomorph.surjective ⟨lCollarCoreHomeomorph q,hq⟩
    let x' : parameterCylinder := ⟨collarUnstretch x,collarUnstretch_mem_cylinder x.property⟩
    have he : lCollarCoreHomeomorph x'=lCollarCoreHomeomorph q := by
      apply Subtype.ext
      rw [lCollarCoreHomeomorph_unstretch]
      exact congrArg Subtype.val hx
    have hh := congrArg (fun y : parameterCylinder => collarStretch (y : UnitSpace))
      (lCollarCoreHomeomorph.injective he)
    change collarStretch (collarUnstretch (x : UnitSpace))=collarStretch (q : UnitSpace) at hh
    rw [show collarStretch (collarUnstretch (x : UnitSpace))=(x : UnitSpace) from
      collarStretchHomeomorph.apply_symm_apply x] at hh
    exact hh ▸ x.property
  · intro hq
    let x : parameterCylinder := ⟨collarStretch q,hq⟩
    have he : (⟨collarUnstretch x,collarUnstretch_mem_cylinder x.property⟩ : parameterCylinder)=q := by
      apply Subtype.ext
      exact collarStretchHomeomorph.symm_apply_apply q
    have hh := lCollarCoreHomeomorph_unstretch x
    rw [he] at hh
    rw [hh]
    exact (lClosedStripSystem.gluedHomeomorph x).property

end RicciVerification.Grushin.Wu
end
