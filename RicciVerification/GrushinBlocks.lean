module

public import RicciVerification.GrushinSourceArcs

/-! The exact I/L source blocks and genuine relative core unknottedness.
Definitions match Wu (2015), page 635: Q_I=[-3,3]²×[0,7], and Q_L is
the printed union of two rectangular boxes. The core is the exact first
24 edges of the checked source list. The actual ambient maps preserve the
whole block, fix its entire frontier, and take that genuine core onto the
literal source I or L arc, with both global metric bounds.
This verifies the finite block unknotting property; regular tubes, marked
annuli and the infinite embedding are further obligations. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

/-- The literal I block from the primary source. -/
def iBlock : Set ThreeSpace :=
  {x | x 0∈Icc (-3 : ℝ) 3 ∧ x 1∈Icc (-3 : ℝ) 3 ∧ x 2∈Icc (0 : ℝ) 7}

/-- The literal union defining the L block in the primary source. -/
def lBlock : Set ThreeSpace :=
  {x | x 0∈Icc (-3 : ℝ) 3 ∧ x 1∈Icc (-3 : ℝ) 3 ∧ x 2∈Icc (0 : ℝ) (13/2)} ∪
  {x | x 0∈Icc (-3 : ℝ) 3 ∧ x 1∈Icc (-3 : ℝ) (7/2) ∧
    x 2∈Icc (1/2 : ℝ) (13/2)}

/-- The actual straight source I segment. -/
def iSourceArc : Set ThreeSpace :=
  affineSegment ℝ (corePoint (0,0,0)) (corePoint (0,0,14))

/-- The actual two-segment source L, with its printed corner. -/
def lSourceArc : Set ThreeSpace :=
  affineSegment ℝ (corePoint (0,0,0)) (corePoint (0,0,7)) ∪
    affineSegment ℝ (corePoint (0,0,7)) (corePoint (0,7,7))

/-- The actual first 24 edges of the exact 25-vertex I core list. -/
def iCoreArc : Set ThreeSpace := initialPolygonArc wuIStage23

/-- The actual first 24 edges of the exact 25-vertex L core list. -/
def lCoreArc : Set ThreeSpace := initialPolygonArc wuLStage23

theorem coreOpenBox_subset_interior_iBlock : coreOpenBox⊆interior iBlock := by
  apply coreOpenBox_isOpen.subset_interior_iff.2
  intro x hx
  exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.1.le,hx.2.1.2.le⟩,
    ⟨hx.2.2.1.le,by linarith [hx.2.2.2]⟩⟩

theorem coreOpenBox_subset_interior_lBlock : coreOpenBox⊆interior lBlock := by
  apply coreOpenBox_isOpen.subset_interior_iff.2
  intro x hx
  exact Or.inl ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.1.le,hx.2.1.2.le⟩,
    ⟨hx.2.2.1.le,hx.2.2.2.le⟩⟩

theorem iSourceArc_eq_initialPolygonArc : iSourceArc=initialPolygonArc wuIStage0 := by
  ext x
  constructor
  · intro hx
    refine ⟨0,by norm_num,?_⟩
    simpa [iSourceArc,wuIStage0,Polygon.edgeSet,finRotate_apply] using hx
  · rintro ⟨i,hi,hx⟩
    fin_cases i
    all_goals norm_num at hi
    simpa [iSourceArc,wuIStage0,Polygon.edgeSet,finRotate_apply] using hx

theorem lSourceArc_eq_initialPolygonArc : lSourceArc=initialPolygonArc wuLSourcePolygon := by
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    · refine ⟨0,by norm_num,?_⟩
      simpa [wuLSourcePolygon,Polygon.edgeSet,finRotate_apply] using hx
    · refine ⟨1,by norm_num,?_⟩
      simpa [wuLSourcePolygon,Polygon.edgeSet,finRotate_apply] using hx
  · rintro ⟨i,hi,hx⟩
    fin_cases i
    all_goals norm_num at hi
    · exact Or.inl (by simpa [wuLSourcePolygon,Polygon.edgeSet,finRotate_apply] using hx)
    · exact Or.inr (by simpa [wuLSourcePolygon,Polygon.edgeSet,finRotate_apply] using hx)

/-- The finite source I core is genuinely unknotted relative to the whole
source block boundary, with an actual globally bilipschitz ambient map. -/
theorem iCore_block_unknot :
    ∃T : ThreeSpace≃ₜThreeSpace, ∃C : ℝ, 1≤C ∧
      (∀x y,dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' iBlock=iBlock ∧ (∀x∈frontier iBlock,T x=x) ∧ T '' iCoreArc=iSourceArc := by
  have h : HasRelativeRealization (coreOpenBox \ wuIClosing) iCoreArc iSourceArc := by
    simpa only [iCoreArc,←iSourceArc_eq_initialPolygonArc] using wuI_relative_core_arc.symm
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := h
  have hs : coreOpenBox \ wuIClosing⊆interior iBlock :=
    fun _ hx => coreOpenBox_subset_interior_iBlock hx.1
  exact ⟨T,C,hC,hCb,image_eq_self_of_relative_fix T hfix (hs.trans interior_subset),
    frontier_fixed_of_relative_fix T hfix hs,hT⟩

/-- The finite source L core is genuinely unknotted relative to the whole
source block boundary, with an actual globally bilipschitz ambient map. -/
theorem lCore_block_unknot :
    ∃T : ThreeSpace≃ₜThreeSpace, ∃C : ℝ, 1≤C ∧
      (∀x y,dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' lBlock=lBlock ∧ (∀x∈frontier lBlock,T x=x) ∧ T '' lCoreArc=lSourceArc := by
  have h : HasRelativeRealization (coreOpenBox \ wuLClosing) lCoreArc lSourceArc := by
    simpa only [lCoreArc,←lSourceArc_eq_initialPolygonArc] using wuL_relative_core_arc.symm
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := h
  have hs : coreOpenBox \ wuLClosing⊆interior lBlock :=
    fun _ hx => coreOpenBox_subset_interior_lBlock hx.1
  exact ⟨T,C,hC,hCb,image_eq_self_of_relative_fix T hfix (hs.trans interior_subset),
    frontier_fixed_of_relative_fix T hfix hs,hT⟩

/-- Restrict an actual block-preserving ambient homeomorphism to a literal
homeomorphism of the block subtype onto itself. -/
def blockRestriction {K : Set ThreeSpace} (T : ThreeSpace≃ₜThreeSpace)
    (hK : T '' K=K) : K≃ₜK :=
  (T.image K).trans (Homeomorph.setCongr hK)

@[simp] theorem blockRestriction_coe {K : Set ThreeSpace} (T : ThreeSpace≃ₜThreeSpace)
    (hK : T '' K=K) (x : K) : (blockRestriction T hK x : ThreeSpace)=T x := rfl

end RicciVerification.Grushin.Wu
end
