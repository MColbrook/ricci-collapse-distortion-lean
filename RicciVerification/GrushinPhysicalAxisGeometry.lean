module

public import RicciVerification.GrushinCoreSubdivision

/-! Exact identification of the genuine physical collar axes with the original
source I/L polygonal arcs. This closes the set-level interface to the checked
relative ambient unknotting theorem; no full complement equivalence is assumed. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

theorem range_iPhysicalAxis_unitArcs : Set.range iPhysicalAxis=⋃j : Fin 49,unitArc iCoreVertices j := by
  apply Set.Subset.antisymm
  · rintro x ⟨t,rfl⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp
      ((Set.ext_iff.mp parameterCylinder_cover (collarAxisParameter t : UnitSpace)).mpr (collarAxisParameter t).property)
    let u : UnitArcTime := ⟨(t : ℝ)-j.val,by
      have h0 : (j.val : ℝ) ≤ (t : ℝ) := hj.2.2.1
      have h1 : (t : ℝ) ≤ (j.val : ℝ)+1 := hj.2.2.2
      constructor <;> linarith⟩
    have he : collarCellHeight j u=t := by apply Subtype.ext; dsimp [collarCellHeight,u]; ring
    rw [←he,iPhysicalAxis_cell]
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [←iChildMap_reference_arc]
    exact Set.mem_image_of_mem _ (referenceArcParameter_mem _ u)
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    rw [←iChildMap_reference_arc] at hj
    obtain ⟨p,hp,rfl⟩ := hj
    rw [←range_referenceArcParameter] at hp
    obtain ⟨u,rfl⟩ := hp
    exact ⟨collarCellHeight j u,iPhysicalAxis_cell j u⟩

theorem range_lPhysicalAxis_unitArcs : Set.range lPhysicalAxis=⋃j : Fin 49,unitArc lCoreVertices j := by
  apply Set.Subset.antisymm
  · rintro x ⟨t,rfl⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp
      ((Set.ext_iff.mp parameterCylinder_cover (collarAxisParameter t : UnitSpace)).mpr (collarAxisParameter t).property)
    let u : UnitArcTime := ⟨(t : ℝ)-j.val,by
      have h0 : (j.val : ℝ) ≤ (t : ℝ) := hj.2.2.1
      have h1 : (t : ℝ) ≤ (j.val : ℝ)+1 := hj.2.2.2
      constructor <;> linarith⟩
    have he : collarCellHeight j u=t := by apply Subtype.ext; dsimp [collarCellHeight,u]; ring
    rw [←he,lPhysicalAxis_cell]
    apply Set.mem_iUnion.mpr
    refine ⟨j,?_⟩
    rw [←lChildMap_reference_arc]
    exact Set.mem_image_of_mem _ (referenceArcParameter_mem _ u)
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    rw [←lChildMap_reference_arc] at hj
    obtain ⟨p,hp,rfl⟩ := hj
    rw [←range_referenceArcParameter] at hp
    obtain ⟨u,rfl⟩ := hp
    exact ⟨collarCellHeight j u,lPhysicalAxis_cell j u⟩

theorem unitArc_union_eq_halfCore_union (k : Fin 2) :
    (⋃j : Fin 49,unitArc (subdivisionCoreVertices k) j)=⋃j : Fin 98,halfCoreSegment k j := by
  have hz : (0 : Fin 3).val=0 := rfl
  have ho : (1 : Fin 3).val=1 := rfl
  have ht : (2 : Fin 3).val=2 := rfl
  have htwo : (1 : ℕ)+1=2 := rfl
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    rcases hj with hj | hj
    · refine Set.mem_iUnion.mpr ⟨⟨2*j.val,by omega⟩,?_⟩
      simpa only [unitPoint,hz,ho,ht,htwo,halfCoreSegment,subdivisionHalfVertex,Nat.add_zero] using hj
    · refine Set.mem_iUnion.mpr ⟨⟨2*j.val+1,by omega⟩,?_⟩
      simpa only [unitPoint,hz,ho,ht,htwo,halfCoreSegment,subdivisionHalfVertex,Nat.add_assoc] using hj
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    let i : Fin 49 := ⟨j.val/2,by omega⟩
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    by_cases he : j.val%2=0
    · left
      have hm : 2*i.val=j.val := by dsimp [i]; omega
      simpa only [unitPoint,hz,ho,ht,htwo,hm,Nat.add_zero,halfCoreSegment,subdivisionHalfVertex] using hj
    · right
      have hm : 2*i.val+1=j.val := by dsimp [i]; omega
      have hm' : 2*i.val+2=j.val+1 := by omega
      simpa only [unitPoint,hz,ho,ht,htwo,hm,hm',halfCoreSegment,subdivisionHalfVertex] using hj

private theorem initialPolygonArc_first24 (p : Polygon UnitSpace 26) :
    initialPolygonArc p=⋃i : Fin 24,segment ℝ (p ⟨i.val,by omega⟩) (p ⟨i.val+1,by omega⟩) := by
  have hedge (i : Fin 26) (hi : i.val < 24) : p.edgeSet ℝ i=
      segment ℝ (p i) (p ⟨i.val+1,by omega⟩) := by
    change affineSegment ℝ (p i) (p (finRotate 26 i))=_
    rw [affineSegment_eq_segment]
    congr 1
    exact congrArg p (by simpa using finRotate_of_lt (by omega : i.val < 25))
  ext x
  constructor
  · rintro ⟨i,hi,hx⟩
    refine Set.mem_iUnion.mpr ⟨⟨i.val,hi⟩,?_⟩
    exact (Set.ext_iff.mp (hedge i hi) x).mp hx
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    refine ⟨⟨i.val,by omega⟩,i.isLt,?_⟩
    exact (Set.ext_iff.mp (hedge ⟨i.val,by omega⟩ i.isLt) x).mpr hi

theorem iCoreArc_eq_coarse_union : iCoreArc=⋃i : Fin 24,
    segment ℝ (corePoint (subdivisionCoarseVertex 0 i.val)) (corePoint (subdivisionCoarseVertex 0 (i.val+1))) := by
  have hv (i : Fin 25) : wuIStage23 ⟨i.val,by omega⟩=corePoint (subdivisionCoarseVertex 0 i.val) := by
    fin_cases i <;> rfl
  rw [iCoreArc,initialPolygonArc_first24]
  apply congrArg Set.iUnion
  funext i
  rw [hv ⟨i.val,by omega⟩,hv ⟨i.val+1,by omega⟩]

theorem lCoreArc_eq_coarse_union : lCoreArc=⋃i : Fin 24,
    segment ℝ (corePoint (subdivisionCoarseVertex 1 i.val)) (corePoint (subdivisionCoarseVertex 1 (i.val+1))) := by
  have hv (i : Fin 25) : wuLStage23 ⟨i.val,by omega⟩=corePoint (subdivisionCoarseVertex 1 i.val) := by
    fin_cases i <;> rfl
  rw [lCoreArc,initialPolygonArc_first24]
  apply congrArg Set.iUnion
  funext i
  rw [hv ⟨i.val,by omega⟩,hv ⟨i.val+1,by omega⟩]

/-- The actual local chart axis is exactly the original source I polygonal arc. -/
theorem range_iPhysicalAxis : Set.range iPhysicalAxis=iCoreArc := by
  rw [range_iPhysicalAxis_unitArcs,iCoreArc_eq_coarse_union,source_coarse_union_eq_half_union]
  exact unitArc_union_eq_halfCore_union 0

/-- The actual local chart axis is exactly the original source L polygonal arc. -/
theorem range_lPhysicalAxis : Set.range lPhysicalAxis=lCoreArc := by
  rw [range_lPhysicalAxis_unitArcs,lCoreArc_eq_coarse_union,source_coarse_union_eq_half_union]
  exact unitArc_union_eq_halfCore_union 1

theorem iTaperedPhysicalAmbient_fix_original_axis {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)
    {q : UnitSpace} (hq : q∈iCoreArc) : iTaperedPhysicalAmbient hε hεi q=q := by
  rw [←range_iPhysicalAxis] at hq
  obtain ⟨t,rfl⟩ := hq
  exact iTaperedPhysicalAmbient_axis hε hεi t

theorem lTaperedPhysicalAmbient_fix_original_axis {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)
    {q : UnitSpace} (hq : q∈lCoreArc) : lTaperedPhysicalAmbient hε hεi q=q := by
  rw [←range_lPhysicalAxis] at hq
  obtain ⟨t,rfl⟩ := hq
  exact lTaperedPhysicalAmbient_axis hε hεi t

end RicciVerification.Grushin.Wu
end
