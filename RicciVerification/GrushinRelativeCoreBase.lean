module

public import RicciVerification.GrushinRelativeCoreICertificates
public import RicciVerification.GrushinRelativeCoreLCertificates
public import RicciVerification.GrushinCoreUnknot
public import RicciVerification.GrushinRelativeFixedEdges

/-! Actual simple starting polygons and the retained source stubs for relative
Wu core moves. Each finite geometry fact is proved by ordinary Lean coordinate
arithmetic. The source L bend is retained explicitly. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

/-- The two actual closing anchor segments for the I core. -/
def wuIClosing : Set ThreeSpace :=
  affineSegment ℝ (corePoint (0,0,14)) (corePoint (20,-20,7)) ∪
    affineSegment ℝ (corePoint (20,-20,7)) (corePoint (0,0,0))

/-- The two actual closing anchor segments for the L core. -/
def wuLClosing : Set ThreeSpace :=
  affineSegment ℝ (corePoint (0,7,7)) (corePoint (20,-20,7)) ∪
    affineSegment ℝ (corePoint (20,-20,7)) (corePoint (0,0,0))

theorem wuRelativeIStartInsert : wuIStage1.insertVertex 0 (corePoint (0,0,3))=wuRelativeIStage0 := by
  apply congrArg (fun v : Fin 5 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 5))
  funext j
  change wuIStage1.insertVertex 0 (corePoint (0,0,3)) j=wuRelativeIStage0 j
  fin_cases j <;> simp [wuIStage1,wuRelativeIStage0,Polygon.insertVertex_apply]

theorem wuRelativeIStartSubdivision : corePoint (0,0,3)=wuIStage1.edgePath ℝ 0 (3/11) := by
  ext j
  fin_cases j <;> norm_num [wuIStage1,corePoint,gridCoord,Polygon.edgePath,
    AffineMap.lineMap_apply,finRotate_apply]

theorem wuRelativeISimple0 : wuRelativeIStage0.IsSimple ℝ := by
  rw [←wuRelativeIStartInsert,wuRelativeIStartSubdivision]
  exact wuISimple1.insertVertex_edgePath 0 (by norm_num)

theorem wuRelativeLStartDelta : wuLStage1.IsDeltaMove ℝ 0 (corePoint (0,0,3)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage1,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLStartInsert : wuLStage1.insertVertex 0 (corePoint (0,0,3))=wuRelativeLStage0 := by
  apply congrArg (fun v : Fin 5 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 5))
  funext j
  change wuLStage1.insertVertex 0 (corePoint (0,0,3)) j=wuRelativeLStage0 j
  fin_cases j <;> simp [wuLStage1,wuRelativeLStage0,Polygon.insertVertex_apply]

theorem wuRelativeLSimple0 : wuRelativeLStage0.IsSimple ℝ := by
  rw [←wuRelativeLStartInsert]
  exact wuRelativeLStartDelta.isSimple_insertVertex wuLSimple1

/-- The literal source L corner, closed with the same unchanged anchor. -/
def wuLSourcePolygon : Polygon ThreeSpace 4 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

/-- Its actual two source stubs, retaining the corner vertex. -/
def wuLSourceSubdivided : Polygon ThreeSpace 6 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,0,7),
    corePoint (0,4,7),corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuRelativeLCornerDelta : wuRelativeLStage0.IsDeltaMove ℝ 1 (corePoint (0,0,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuRelativeLStage0,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuRelativeLCornerInsert :
    wuRelativeLStage0.insertVertex 1 (corePoint (0,0,7))=wuLSourceSubdivided := by
  apply congrArg (fun v : Fin 6 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 6))
  funext j
  change wuRelativeLStage0.insertVertex 1 (corePoint (0,0,7)) j=wuLSourceSubdivided j
  fin_cases j <;> simp [wuRelativeLStage0,wuLSourceSubdivided,Polygon.insertVertex_apply]

theorem wuRelativeLCornerBox :
    wuRelativeLStage0 1∈coreOpenBox ∧
    wuRelativeLStage0 (finRotate 5 1)∈coreOpenBox ∧
    corePoint (0,0,7)∈coreOpenBox := by
  norm_num [coreOpenBox,wuRelativeLStage0,corePoint,gridCoord,finRotate_apply]

end RicciVerification.Grushin.Wu
end
