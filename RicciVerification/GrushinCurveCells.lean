module

public import RicciVerification.GrushinCurveSpace

/-! Actual graph-directed child maps, endpoints and the exact 49 time cells.
All geometric and time-cover data are proved for the literal source system.
This module prepares, but does not assume, an infinite fixed curve. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def curveVertices (k : CurveKind) : List GridPoint := if k=0 then iCoreVertices else lCoreVertices

def curveChild (k : CurveKind) (j : Fin 49) : UnitSpace→UnitSpace :=
  if k=0 then iChildMap j else lChildMap j

def curveChildKind (k : CurveKind) (j : Fin 49) : CurveKind :=
  if UnitStraight (curveVertices k) j then 0 else 1

theorem curveChild_continuous (k : CurveKind) (j : Fin 49) : Continuous (curveChild k j) := by
  by_cases hk : k=0
  · have hc : Continuous (iChildMap j) := (unitSimilarityHomeomorph _ _).continuous
    simpa only [curveChild,hk,ite_true] using hc
  · have hc : Continuous (lChildMap j) := (unitSimilarityHomeomorph _ _).continuous
    simpa only [curveChild,hk,ite_false] using hc

theorem curveChild_dist (k : CurveKind) (j : Fin 49) (x y : UnitSpace) :
    dist (curveChild k j x) (curveChild k j y)=dist x y/7 := by
  by_cases hk : k=0
  · simpa only [curveChild,hk,ite_true] using iChildMap_dist j x y
  · simpa only [curveChild,hk,ite_false] using lChildMap_dist j x y

/-- Actual chosen child parents are mapped into the literal parent region. -/
theorem curveChild_mem_parent (k : CurveKind) (j : Fin 49) {q : UnitSpace}
    (hq : q∈curveParent (curveChildKind k j)) : curveChild k j q∈curveParent k := by
  fin_cases k
  · by_cases h : UnitStraight iCoreVertices j
    · have hp : q∈iBlock := by simpa [curveParent,curveChildKind,curveVertices,h] using hq
      have hc : iChildMap j q∈iChildBlock j := by
        simp only [iChildBlock,h,ite_true]
        exact Set.mem_image_of_mem _ hp
      simpa [curveChild,curveParent] using iChildBlock_subset_parent j hc
    · have hp : q∈lBlock := by simpa [curveParent,curveChildKind,curveVertices,h] using hq
      have hc : iChildMap j q∈iChildBlock j := by
        simp only [iChildBlock,h,ite_false]
        exact Set.mem_image_of_mem _ hp
      simpa [curveChild,curveParent] using iChildBlock_subset_parent j hc
  · by_cases h : UnitStraight lCoreVertices j
    · have hp : q∈iBlock := by simpa [curveParent,curveChildKind,curveVertices,h] using hq
      have hc : lChildMap j q∈lChildBlock j := by
        simp only [lChildBlock,h,ite_true]
        exact Set.mem_image_of_mem _ hp
      simpa [curveChild,curveParent] using lChildBlock_subset_parent j hc
    · have hp : q∈lBlock := by simpa [curveParent,curveChildKind,curveVertices,h] using hq
      have hc : lChildMap j q∈lChildBlock j := by
        simp only [lChildBlock,h,ite_false]
        exact Set.mem_image_of_mem _ hp
      simpa [curveChild,curveParent] using lChildBlock_subset_parent j hc

private theorem origin_eq_corePoint : (0 : UnitSpace)=corePoint (0,0,0) := by
  ext r
  fin_cases r <;> norm_num [corePoint,gridCoord]

theorem curveChild_start (k : CurveKind) (j : Fin 49) :
    curveChild k j 0=corePoint (unitPoint (curveVertices k) j 0) := by
  rw [origin_eq_corePoint]
  fin_cases k
  · exact iChildMap_start j
  · exact lChildMap_start j

theorem curveEndpoint_zero : curveEndpoint 0=corePoint (0,0,14) := by
  ext r
  fin_cases r <;> norm_num [curveEndpoint,corePoint,gridCoord,stripPoint]

theorem curveEndpoint_one : curveEndpoint 1=corePoint (0,7,7) := by
  ext r
  fin_cases r <;> norm_num [curveEndpoint,corePoint,gridCoord,stripPoint]

theorem curveChild_end (k : CurveKind) (j : Fin 49) :
    curveChild k j (curveEndpoint (curveChildKind k j))=corePoint (unitPoint (curveVertices k) j 2) := by
  fin_cases k
  · by_cases h : UnitStraight iCoreVertices j
    · simpa [curveChild,curveChildKind,curveVertices,h,curveEndpoint_zero,curveEndpoint_one]
        using iChildMap_straight_end j h
    · simpa [curveChild,curveChildKind,curveVertices,h,curveEndpoint_zero,curveEndpoint_one]
        using iChildMap_bent_end j h
  · by_cases h : UnitStraight lCoreVertices j
    · simpa [curveChild,curveChildKind,curveVertices,h,curveEndpoint_zero,curveEndpoint_one]
        using lChildMap_straight_end j h
    · simpa [curveChild,curveChildKind,curveVertices,h,curveEndpoint_zero,curveEndpoint_one]
        using lChildMap_bent_end j h

theorem source_curve_parent_endpoints :
    unitPoint iCoreVertices 0 0=(0,0,0) ∧ unitPoint lCoreVertices 0 0=(0,0,0) ∧
    unitPoint iCoreVertices 48 2=(0,0,14) ∧ unitPoint lCoreVertices 48 2=(0,7,7) := by decide

theorem curveChild_first_start (k : CurveKind) : curveChild k 0 0=0 := by
  rw [curveChild_start]
  fin_cases k
  · simp only [curveVertices,Fin.reduceEq,ite_true,source_curve_parent_endpoints.1]
    exact origin_eq_corePoint.symm
  · simp only [curveVertices,Fin.reduceEq,ite_false,source_curve_parent_endpoints.2.1]
    exact origin_eq_corePoint.symm

theorem curveChild_last_end (k : CurveKind) :
    curveChild k 48 (curveEndpoint (curveChildKind k 48))=curveEndpoint k := by
  rw [curveChild_end]
  fin_cases k
  · change corePoint (unitPoint iCoreVertices 48 2)=curveEndpoint 0
    exact (congrArg corePoint source_curve_parent_endpoints.2.2.1).trans curveEndpoint_zero.symm
  · change corePoint (unitPoint lCoreVertices 48 2)=curveEndpoint 1
    exact (congrArg corePoint source_curve_parent_endpoints.2.2.2).trans curveEndpoint_one.symm

theorem curveChild_endpoint_seam (k : CurveKind) (j : Fin 48) :
    curveChild k j.castSucc (curveEndpoint (curveChildKind k j.castSucc))=curveChild k j.succ 0 := by
  rw [curveChild_end,curveChild_start]
  fin_cases k
  · exact congrArg corePoint (source_child_endpoint_match.1 j)
  · exact congrArg corePoint (source_child_endpoint_match.2 j)

def curveBand (j : Fin 49) : Set CurveTime :=
  {t | (j.val : ℝ) ≤ 49*(t : ℝ) ∧ 49*(t : ℝ) ≤ (j.val : ℝ)+1}

theorem curveBand_isClosed (j : Fin 49) : IsClosed (curveBand j) :=
  isClosed_Icc.preimage (by fun_prop : Continuous (fun t : CurveTime => 49*(t : ℝ)))

theorem curveBand_cover : (⋃j : Fin 49,curveBand j)=Set.univ := by
  ext t
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  let q := stripPoint 0 0 (49*(t : ℝ))
  have hq : q∈parameterCylinder := by
    refine ⟨?_,?_,?_,?_⟩
    · change (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7)
      norm_num
    · change (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7)
      norm_num
    · change 0 ≤ 49*(t : ℝ)
      linarith [t.property.1]
    · change 49*(t : ℝ) ≤ 49
      linarith [t.property.2]
  have hq' := (Set.ext_iff.1 parameterCylinder_cover q).mpr hq
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hq'
  exact ⟨j,hj.2.2⟩

def curveBandTime (j : Fin 49) (t : curveBand j) : CurveTime :=
  ⟨49*(t.1 : ℝ)-(j.val : ℝ),by
    constructor <;> linarith [t.property.1,t.property.2]⟩

theorem continuous_curveBandTime (j : Fin 49) : Continuous (curveBandTime j) := by
  exact (by fun_prop : Continuous (fun t : curveBand j => 49*(t.1 : ℝ)-(j.val : ℝ))).subtype_mk _

theorem curveBandTime_eq_zero (j : Fin 49) (t : curveBand j) (ht : 49*(t.1 : ℝ)=(j.val : ℝ)) :
    curveBandTime j t=0 := by
  apply Subtype.ext
  change 49*(t.1 : ℝ)-(j.val : ℝ)=0
  linarith

theorem curveBandTime_eq_one (j : Fin 49) (t : curveBand j) (ht : 49*(t.1 : ℝ)=(j.val : ℝ)+1) :
    curveBandTime j t=1 := by
  apply Subtype.ext
  change 49*(t.1 : ℝ)-(j.val : ℝ)=1
  linarith

theorem curveBand_overlap {i j : Fin 49} (hij : i.val<j.val) {t : CurveTime}
    (hi : t∈curveBand i) (hj : t∈curveBand j) :
    j.val=i.val+1 ∧ 49*(t : ℝ)=(i.val : ℝ)+1 := by
  have hcast : (j.val : ℝ) ≤ (i.val : ℝ)+1 := hj.1.trans hi.2
  have hnat : j.val ≤ i.val+1 := by exact_mod_cast hcast
  have heq : j.val=i.val+1 := by omega
  refine ⟨heq,?_⟩
  have hlo := hj.1
  rw [heq,Nat.cast_add,Nat.cast_one] at hlo
  exact le_antisymm hi.2 hlo

end RicciVerification.Grushin.Wu
end
