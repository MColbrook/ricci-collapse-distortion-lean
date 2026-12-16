module

public import RicciVerification.GrushinMixedChildCoordinates

/-! Actual transverse Euclidean similarities for all original signed child
frames. The omitted reference coordinate is exactly physical vertical.
Projection does not depend on that coordinate. The induced affine plane
map is surjective and has exact distance scale1/7. No section or interface
classification is assumed. Canonical affine composition, signed isometries
and Euclidean distance identities are reused (Mathlib, Apache2). -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def crossCoordinatesLinear : UnitSpace→ₗ[ℝ]CrossSpace where
  toFun := crossCoordinates
  map_add' p q := by ext k;fin_cases k <;> rfl
  map_smul' a p := by ext k;fin_cases k <;> rfl

 def iReferencePlaneInsert (j : Fin 49) : CrossSpace→ₗ[ℝ]UnitSpace where
  toFun p := if iPhysicalHeightCode j=0 then stripPoint 0 (p 0) (p 1)
    else if iPhysicalHeightCode j=1 then stripPoint (p 0) 0 (p 1)
    else stripPoint (p 0) (p 1) 0
  map_add' p q := by
    by_cases h0 : iPhysicalHeightCode j=0 <;> by_cases h1 : iPhysicalHeightCode j=1 <;>
      ext k <;> fin_cases k <;> simp [h0,h1,stripPoint,PiLp.add_apply]
  map_smul' a p := by
    by_cases h0 : iPhysicalHeightCode j=0 <;> by_cases h1 : iPhysicalHeightCode j=1 <;>
      ext k <;> fin_cases k <;> simp [h0,h1,stripPoint,PiLp.smul_apply]

 def iReferencePlaneDrop (j : Fin 49) (q : UnitSpace) : CrossSpace :=
    if iPhysicalHeightCode j=0 then WithLp.toLp 2 ![q 1,q 2]
    else if iPhysicalHeightCode j=1 then WithLp.toLp 2 ![q 0,q 2]
    else WithLp.toLp 2 ![q 0,q 1]

 def iChildPlaneAffine (j : Fin 49) : CrossSpace→ᵃ[ℝ]CrossSpace :=
    crossCoordinatesLinear.toAffineMap.comp
      ((unitSimilarityAffine (unitPoint iCoreVertices j 0)
        (signedAxisIsometry (iUnitPermutation j) (unitNeg iCoreVertices j))).comp
          (iReferencePlaneInsert j).toAffineMap)

 theorem iReferencePlaneDrop_insert (j : Fin 49) (p : CrossSpace) :
    iReferencePlaneDrop j (iReferencePlaneInsert j p)=p := by
  by_cases h0 : iPhysicalHeightCode j=0 <;> by_cases h1 : iPhysicalHeightCode j=1 <;>
    ext k <;> fin_cases k <;> simp [iReferencePlaneDrop,iReferencePlaneInsert,h0,h1,stripPoint]

 theorem iReferencePlaneInsert_drop_other (j : Fin 49) (q : UnitSpace) (k : Fin 3)
    (hk : k≠iPhysicalHeightCode j) : iReferencePlaneInsert j (iReferencePlaneDrop j q) k=q k := by
  have hc : iPhysicalHeightCode j=0 ∨ iPhysicalHeightCode j=1 ∨ iPhysicalHeightCode j=2 := by omega
  rcases hc with h | h | h <;> fin_cases k <;>
    simp_all [iReferencePlaneInsert,iReferencePlaneDrop,stripPoint]

 theorem iReferencePlaneInsert_vertical_zero (j : Fin 49) (p : CrossSpace) :
    iReferencePlaneInsert j p (iPhysicalHeightCode j)=0 := by
  have hc : iPhysicalHeightCode j=0 ∨ iPhysicalHeightCode j=1 ∨ iPhysicalHeightCode j=2 := by omega
  rcases hc with h | h | h <;> simp [iReferencePlaneInsert,h,stripPoint]

 theorem iReferencePlaneInsert_dist (j : Fin 49) (p q : CrossSpace) :
    dist (iReferencePlaneInsert j p) (iReferencePlaneInsert j q)=dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hc : iPhysicalHeightCode j=0 ∨ iPhysicalHeightCode j=1 ∨ iPhysicalHeightCode j=2 := by omega
  rcases hc with h | h | h <;>
    simp [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two,
      PiLp.sub_apply,iReferencePlaneInsert,h,stripPoint]

 theorem iChildMap_cross_congr (j : Fin 49) {p q : UnitSpace}
    (h : ∀k : Fin 3,k≠iPhysicalHeightCode j → p k=q k) :
    crossCoordinates (iChildMap j p)=crossCoordinates (iChildMap j q) := by
  have he : ∀r : Fin 3,r≠2 → iChildMap j p r=iChildMap j q r := by
    intro r hr
    let k := (iUnitPermutation j).symm r
    have hp : iUnitPermutation j k=r := (iUnitPermutation j).apply_symm_apply r
    have hk : k≠iPhysicalHeightCode j := by
      intro hbad
      have hv : iUnitPermutation j (iPhysicalHeightCode j)=2 := (source_axis_inverses.1 j 2).2
      exact hr (hp.symm.trans ((congrArg (iUnitPermutation j) hbad).trans hv))
    have hpk := h k hk
    have h1 := iChildMap_apply_permutation j p k
    have h2 := iChildMap_apply_permutation j q k
    rw [hp,hpk] at h1
    rw [hp] at h2
    exact h1.trans h2.symm
  ext r
  fin_cases r
  · exact he 0 (by decide)
  · exact he 1 (by decide)

 theorem iChildPlaneAffine_apply (j : Fin 49) (p : CrossSpace) :
    iChildPlaneAffine j p=crossCoordinates (iChildMap j (iReferencePlaneInsert j p)) := rfl

 theorem iChildPlaneAffine_projection (j : Fin 49) (q : UnitSpace) :
    iChildPlaneAffine j (iReferencePlaneDrop j q)=crossCoordinates (iChildMap j q) := by
  rw [iChildPlaneAffine_apply]
  exact iChildMap_cross_congr j (fun k hk => iReferencePlaneInsert_drop_other j q k hk)

 theorem iChildPlaneInsert_height (j : Fin 49) (p : CrossSpace) :
    iChildMap j (iReferencePlaneInsert j p) 2=corePoint (unitPoint iCoreVertices j 0) 2 := by
  rw [iChildMap_vertical_coordinate]
  unfold iReferenceVerticalCoordinate
  rw [iReferencePlaneInsert_vertical_zero]
  split_ifs <;> ring

 theorem iChildPlaneAffine_dist (j : Fin 49) (p q : CrossSpace) :
    dist (iChildPlaneAffine j p) (iChildPlaneAffine j q)=dist p q/7 := by
  have hr (v : CrossSpace) :
      joinCrossHeight (crossCoordinates (iChildMap j (iReferencePlaneInsert j v)))
        (corePoint (unitPoint iCoreVertices j 0) 2)=iChildMap j (iReferencePlaneInsert j v) := by
    calc
      _ = joinCrossHeight (crossCoordinates (iChildMap j (iReferencePlaneInsert j v)))
          (iChildMap j (iReferencePlaneInsert j v) 2) :=
        congrArg (joinCrossHeight (crossCoordinates (iChildMap j (iReferencePlaneInsert j v))))
          (iChildPlaneInsert_height j v).symm
      _ = _ := joinCrossHeight_crossCoordinates _
  rw [iChildPlaneAffine_apply,iChildPlaneAffine_apply]
  calc
    _ = dist (joinCrossHeight (crossCoordinates (iChildMap j (iReferencePlaneInsert j p)))
        (corePoint (unitPoint iCoreVertices j 0) 2))
      (joinCrossHeight (crossCoordinates (iChildMap j (iReferencePlaneInsert j q)))
        (corePoint (unitPoint iCoreVertices j 0) 2)) := (dist_joinCrossHeight_same_height _ _ _).symm
    _ = dist (iChildMap j (iReferencePlaneInsert j p)) (iChildMap j (iReferencePlaneInsert j q)) := by rw [hr,hr]
    _ = dist (iReferencePlaneInsert j p) (iReferencePlaneInsert j q)/7 := iChildMap_dist j _ _
    _ = _ := by rw [iReferencePlaneInsert_dist]

 theorem iChildPlaneAffine_surjective (j : Fin 49) : Function.Surjective (iChildPlaneAffine j) := by
  intro w
  let q := (iSimilarityHomeomorph j).symm (joinCrossHeight w (corePoint (unitPoint iCoreVertices j 0) 2))
  refine ⟨iReferencePlaneDrop j q,?_⟩
  rw [iChildPlaneAffine_projection]
  have he : iChildMap j q=joinCrossHeight w (corePoint (unitPoint iCoreVertices j 0) 2) :=
    (iSimilarityHomeomorph j).apply_symm_apply _
  rw [he]
  exact crossCoordinates_joinCrossHeight _ _

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iReferencePlaneInsert
#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneDrop_insert
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneInsert_drop_other
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneInsert_vertical_zero
#print axioms RicciVerification.Grushin.Wu.iReferencePlaneInsert_dist
#print axioms RicciVerification.Grushin.Wu.iChildMap_cross_congr
#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine_apply
#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine_projection
#print axioms RicciVerification.Grushin.Wu.iChildPlaneInsert_height
#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine_dist
#print axioms RicciVerification.Grushin.Wu.iChildPlaneAffine_surjective
