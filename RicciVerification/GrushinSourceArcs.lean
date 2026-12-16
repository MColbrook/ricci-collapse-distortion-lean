module

public import RicciVerification.GrushinRelativeCoreAssembly
public import RicciVerification.GrushinPolygonArc

/-! Exact relative realization of the source I and L arcs.
The auxiliary anchor segments are fixed pointwise, then removed using actual
simple-polygon edge intersections. The two retained endpoints are fixed too.
Thus the final sets are genuine initial core arcs, not auxiliary closed loops.
No regular tube or infinite Grushin embedding is asserted. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

/-- A relative realization fixing F also fixes every subset E of F. -/
theorem HasRelativeRealization.union_fixed {U A B F E : Set ThreeSpace}
    (h : HasRelativeRealization (U \ F) A B) (hEF : E⊆F) :
    HasRelativeRealization (U \ F) (A∪E) (B∪E) := by
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := h
  refine ⟨T,C,hC,hCb,hfix,?_⟩
  have he : T '' E=E := by
    have hfixed : ∀x∈E,T x=x := fun x hx => hfix x (fun h => h.2 (hEF hx))
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [hfixed y hy] using hy
    · intro hx
      exact ⟨x,hx,hfixed x hx⟩
  rw [Set.image_union,hT,he]

theorem wuRelativeIStart_boundary : wuRelativeIStage0.boundary ℝ=wuIStage0.boundary ℝ := by
  rw [←wuRelativeIStartInsert,wuRelativeIStartSubdivision,
    Polygon.boundary_insertVertex_edgePath wuIStage1 0 (by norm_num)]
  rw [←wuIInsert1,wuISubdivision1,
    Polygon.boundary_insertVertex_edgePath wuIStage0 0 (by norm_num)]

def wuLSourceFirstSubdivision : Polygon ThreeSpace 5 :=
  ⟨![corePoint (0,0,0),corePoint (0,0,3),corePoint (0,0,7),
    corePoint (0,7,7),corePoint (20,-20,7)]⟩

theorem wuLSourceFirstInsert :
    wuLSourcePolygon.insertVertex 0 (corePoint (0,0,3))=wuLSourceFirstSubdivision := by
  apply congrArg (fun v : Fin 5 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 5))
  funext j
  change wuLSourcePolygon.insertVertex 0 (corePoint (0,0,3)) j=wuLSourceFirstSubdivision j
  fin_cases j <;> simp [wuLSourcePolygon,wuLSourceFirstSubdivision,Polygon.insertVertex_apply]

theorem wuLSourceFirstPoint : corePoint (0,0,3)=wuLSourcePolygon.edgePath ℝ 0 (3/7) := by
  ext j
  fin_cases j <;> norm_num [wuLSourcePolygon,corePoint,gridCoord,Polygon.edgePath,
    AffineMap.lineMap_apply,finRotate_apply]

theorem wuLSourceSecondInsert :
    wuLSourceFirstSubdivision.insertVertex 2 (corePoint (0,4,7))=wuLSourceSubdivided := by
  apply congrArg (fun v : Fin 6 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 6))
  funext j
  change wuLSourceFirstSubdivision.insertVertex 2 (corePoint (0,4,7)) j=wuLSourceSubdivided j
  fin_cases j <;> simp [wuLSourceFirstSubdivision,wuLSourceSubdivided,Polygon.insertVertex_apply]

theorem wuLSourceSecondPoint : corePoint (0,4,7)=
    wuLSourceFirstSubdivision.edgePath ℝ 2 (4/7) := by
  ext j
  fin_cases j <;> norm_num [wuLSourceFirstSubdivision,corePoint,gridCoord,Polygon.edgePath,
    AffineMap.lineMap_apply,finRotate_apply]

theorem wuLSourceSubdivided_boundary : wuLSourceSubdivided.boundary ℝ=wuLSourcePolygon.boundary ℝ := by
  rw [←wuLSourceSecondInsert,wuLSourceSecondPoint,
    Polygon.boundary_insertVertex_edgePath wuLSourceFirstSubdivision 2 (by norm_num)]
  rw [←wuLSourceFirstInsert,wuLSourceFirstPoint,
    Polygon.boundary_insertVertex_edgePath wuLSourcePolygon 0 (by norm_num)]

theorem wuRelativeLCornerRealization :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuRelativeLStage0.boundary ℝ) (wuLSourcePolygon.boundary ℝ) := by
  rw [←wuLSourceSubdivided_boundary,←wuRelativeLCornerInsert]
  apply relative_delta_boundary_fixedSet wuRelativeLSimple0 wuRelativeLCornerDelta
    wuRelativeLCornerBox.1 wuRelativeLCornerBox.2.1 wuRelativeLCornerBox.2.2
  intro x hx
  rcases hx with hx | hx
  · refine ⟨3,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage0,finRotate_apply] using hx
  · refine ⟨4,by decide,?_⟩
    simpa [Polygon.edgeSet,wuRelativeLStage0,finRotate_apply] using hx

theorem wuI_relative_closed_core :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (wuIStage0.boundary ℝ) (wuIStage23.boundary ℝ) := by
  simpa only [wuRelativeIStart_boundary,wuRelativeIFinal] using wuRelativeIFull

theorem wuL_relative_closed_core :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (wuLSourcePolygon.boundary ℝ) (wuLStage23.boundary ℝ) := by
  simpa only [wuRelativeLFinal] using wuRelativeLCornerRealization.symm.trans wuRelativeLFull

theorem wuLSourceDelta : wuLStage0.IsDeltaMove ℝ 0 (corePoint (0,0,7)) := by
  apply isDeltaMove_of_coordinate_relations
  · apply affineIndependent_triple_of_coordinates
    intro x y z hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj t a b d ht0 ht1 ha hb hd hsum hcoords
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    fin_cases j
    all_goals norm_num at hj
    all_goals try norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h0
    all_goals try norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h1
    all_goals try norm_num [wuLStage0,corePoint,gridCoord,finRotate_apply] at h2
    all_goals first
      | exact Or.inl ⟨by linarith,by linarith,by linarith⟩
      | exact Or.inr ⟨by linarith,by linarith,by linarith⟩
      | exfalso; linarith

theorem wuLSourceInsert : wuLStage0.insertVertex 0 (corePoint (0,0,7))=wuLSourcePolygon := by
  apply congrArg (fun v : Fin 4 → ThreeSpace => (⟨v⟩ : Polygon ThreeSpace 4))
  funext j
  change wuLStage0.insertVertex 0 (corePoint (0,0,7)) j=wuLSourcePolygon j
  fin_cases j <;> simp [wuLStage0,wuLSourcePolygon,Polygon.insertVertex_apply]

theorem wuLSourceSimple : wuLSourcePolygon.IsSimple ℝ := by
  rw [←wuLSourceInsert]
  exact wuLSourceDelta.isSimple_insertVertex wuLSimple0

theorem wuI_relative_core_arc :
    HasRelativeRealization (coreOpenBox \ wuIClosing)
      (initialPolygonArc wuIStage0) (initialPolygonArc wuIStage23) := by
  have hF0 : polygonClosingEdges wuIStage0=wuIClosing := by
    simp [polygonClosingEdges,wuIStage0,wuIClosing,Polygon.edgeSet,finRotate_apply]
  have hF1 : polygonClosingEdges wuIStage23=wuIClosing := by
    simp [polygonClosingEdges,wuIStage23,wuIClosing,Polygon.edgeSet,finRotate_apply]
  have hE0 : ({wuIStage0 0,wuIStage0 ⟨1,by omega⟩} : Set ThreeSpace)=
      {corePoint (0,0,0),corePoint (0,0,14)} := rfl
  have hE1 : ({wuIStage23 0,wuIStage23 ⟨24,by omega⟩} : Set ThreeSpace)=
      {corePoint (0,0,0),corePoint (0,0,14)} := rfl
  have hEF : ({corePoint (0,0,0),corePoint (0,0,14)} : Set ThreeSpace)⊆wuIClosing := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (right_mem_affineSegment ℝ _ _)
    · exact Or.inl (left_mem_affineSegment ℝ _ _)
  rw [initialPolygonArc_eq_diff_union wuISimple0,
    initialPolygonArc_eq_diff_union (by simpa only [←wuRelativeIFinal] using wuRelativeISimple21),
    hF0,hF1,hE0,hE1]
  exact wuI_relative_closed_core.diff_fixed.union_fixed hEF

theorem wuL_relative_core_arc :
    HasRelativeRealization (coreOpenBox \ wuLClosing)
      (initialPolygonArc wuLSourcePolygon) (initialPolygonArc wuLStage23) := by
  have hF0 : polygonClosingEdges wuLSourcePolygon=wuLClosing := by
    simp [polygonClosingEdges,wuLSourcePolygon,wuLClosing,Polygon.edgeSet,finRotate_apply]
  have hF1 : polygonClosingEdges wuLStage23=wuLClosing := by
    simp [polygonClosingEdges,wuLStage23,wuLClosing,Polygon.edgeSet,finRotate_apply]
  have hE0 : ({wuLSourcePolygon 0,wuLSourcePolygon ⟨2,by omega⟩} : Set ThreeSpace)=
      {corePoint (0,0,0),corePoint (0,7,7)} := rfl
  have hE1 : ({wuLStage23 0,wuLStage23 ⟨24,by omega⟩} : Set ThreeSpace)=
      {corePoint (0,0,0),corePoint (0,7,7)} := rfl
  have hEF : ({corePoint (0,0,0),corePoint (0,7,7)} : Set ThreeSpace)⊆wuLClosing := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (right_mem_affineSegment ℝ _ _)
    · exact Or.inl (left_mem_affineSegment ℝ _ _)
  rw [initialPolygonArc_eq_diff_union wuLSourceSimple,
    initialPolygonArc_eq_diff_union (by simpa only [←wuRelativeLFinal] using wuRelativeLSimple21),
    hF0,hF1,hE0,hE1]
  exact wuL_relative_closed_core.diff_fixed.union_fixed hEF

end RicciVerification.Grushin.Wu
end
