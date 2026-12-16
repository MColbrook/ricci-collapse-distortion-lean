module

public import RicciVerification.GrushinChildFaces

/-! Actual source centreline association for the child similarities.
The signed finite axis codes are converted into real coordinate formulas;
source start, midpoint and terminal vertices are mapped exactly onto the
checked actual core vertices. Affine segment images then give the actual
unit arc, not merely a neighbouring rational box. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

/-- Signed source axis codes compute the actual Euclidean isometry. -/
theorem signedAxis_coordinates (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (axis : Fin 3→GridPoint)
    (haxis : ∀k r,gridCoord (axis k) r=if p k=r then (if neg k then -1 else 1) else 0)
    (q : UnitSpace) (r : Fin 3) :
    signedAxisIsometry p neg q r=∑k : Fin 3,q k*(gridCoord (axis k) r : ℝ) := by
  obtain ⟨k,rfl⟩ := p.surjective r
  rw [signedAxisIsometry_apply_perm]
  cases hn : neg k <;> simp [haxis,p.injective.eq_iff,hn]

theorem iChildMap_coordinate (j : Fin 49) (q : UnitSpace) (r : Fin 3) :
    iChildMap j q r=corePoint (unitPoint iCoreVertices j 0) r+
      (1/7)*(∑k : Fin 3,q k*(gridCoord (unitAxis iCoreVertices j k) r : ℝ)) := by
  change corePoint (unitPoint iCoreVertices j 0) r+(1/7)*
    (signedAxisIsometry (iUnitPermutation j) (unitNeg iCoreVertices j) q) r=_
  rw [signedAxis_coordinates (iUnitPermutation j) (unitNeg iCoreVertices j)
    (unitAxis iCoreVertices j) (source_axis_codes.1 j)]

theorem iChildMap_start (j : Fin 49) :
    iChildMap j (corePoint (0,0,0))=corePoint (unitPoint iCoreVertices j 0) := by
  ext r
  rw [iChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord]

theorem iChildMap_middle (j : Fin 49) :
    iChildMap j (corePoint (0,0,7))=corePoint (unitPoint iCoreVertices j 1) := by
  ext r
  rw [iChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord,unitAxis,unitAxisZ,gridSub] <;>
    push_cast <;> ring

theorem iChildMap_straight_end (j : Fin 49) (h : UnitStraight iCoreVertices j) :
    iChildMap j (corePoint (0,0,14))=corePoint (unitPoint iCoreVertices j 2) := by
  have h0 : (2 : ℝ)*((unitPoint iCoreVertices j 1).1 : ℝ)=
      ((unitPoint iCoreVertices j 0).1 : ℝ)+((unitPoint iCoreVertices j 2).1 : ℝ) := by exact_mod_cast h.1
  have h1 : (2 : ℝ)*((unitPoint iCoreVertices j 1).2.1 : ℝ)=
      ((unitPoint iCoreVertices j 0).2.1 : ℝ)+((unitPoint iCoreVertices j 2).2.1 : ℝ) := by exact_mod_cast h.2.1
  have h2 : (2 : ℝ)*((unitPoint iCoreVertices j 1).2.2 : ℝ)=
      ((unitPoint iCoreVertices j 0).2.2 : ℝ)+((unitPoint iCoreVertices j 2).2.2 : ℝ) := by exact_mod_cast h.2.2
  ext r
  rw [iChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord,unitAxis,unitAxisZ,gridSub] <;>
    push_cast <;> linarith

theorem iChildMap_bent_end (j : Fin 49) (h : ¬UnitStraight iCoreVertices j) :
    iChildMap j (corePoint (0,7,7))=corePoint (unitPoint iCoreVertices j 2) := by
  ext r
  rw [iChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord,unitAxis,
    unitAxisZ,unitAxisY,h,gridSub] <;> push_cast <;> ring

theorem lChildMap_coordinate (j : Fin 49) (q : UnitSpace) (r : Fin 3) :
    lChildMap j q r=corePoint (unitPoint lCoreVertices j 0) r+
      (1/7)*(∑k : Fin 3,q k*(gridCoord (unitAxis lCoreVertices j k) r : ℝ)) := by
  change corePoint (unitPoint lCoreVertices j 0) r+(1/7)*
    (signedAxisIsometry (lUnitPermutation j) (unitNeg lCoreVertices j) q) r=_
  rw [signedAxis_coordinates (lUnitPermutation j) (unitNeg lCoreVertices j)
    (unitAxis lCoreVertices j) (source_axis_codes.2 j)]

theorem lChildMap_start (j : Fin 49) :
    lChildMap j (corePoint (0,0,0))=corePoint (unitPoint lCoreVertices j 0) := by
  ext r
  rw [lChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord]

theorem lChildMap_middle (j : Fin 49) :
    lChildMap j (corePoint (0,0,7))=corePoint (unitPoint lCoreVertices j 1) := by
  ext r
  rw [lChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord,unitAxis,unitAxisZ,gridSub] <;>
    push_cast <;> ring

theorem lChildMap_straight_end (j : Fin 49) (h : UnitStraight lCoreVertices j) :
    lChildMap j (corePoint (0,0,14))=corePoint (unitPoint lCoreVertices j 2) := by
  have h0 : (2 : ℝ)*((unitPoint lCoreVertices j 1).1 : ℝ)=
      ((unitPoint lCoreVertices j 0).1 : ℝ)+((unitPoint lCoreVertices j 2).1 : ℝ) := by exact_mod_cast h.1
  have h1 : (2 : ℝ)*((unitPoint lCoreVertices j 1).2.1 : ℝ)=
      ((unitPoint lCoreVertices j 0).2.1 : ℝ)+((unitPoint lCoreVertices j 2).2.1 : ℝ) := by exact_mod_cast h.2.1
  have h2 : (2 : ℝ)*((unitPoint lCoreVertices j 1).2.2 : ℝ)=
      ((unitPoint lCoreVertices j 0).2.2 : ℝ)+((unitPoint lCoreVertices j 2).2.2 : ℝ) := by exact_mod_cast h.2.2
  ext r
  rw [lChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord,unitAxis,unitAxisZ,gridSub] <;>
    push_cast <;> linarith

theorem lChildMap_bent_end (j : Fin 49) (h : ¬UnitStraight lCoreVertices j) :
    lChildMap j (corePoint (0,7,7))=corePoint (unitPoint lCoreVertices j 2) := by
  ext r
  rw [lChildMap_coordinate]
  fin_cases r <;> norm_num [Fin.sum_univ_three,corePoint,gridCoord,unitAxis,
    unitAxisZ,unitAxisY,h,gridSub] <;> push_cast <;> ring

/-- The actual global source similarity as an affine map. -/
def unitSimilarityAffine (origin : GridPoint) (e : UnitSpace≃ₗᵢ[ℝ]UnitSpace) : UnitSpace→ᵃ[ℝ]UnitSpace where
  toFun := unitSimilarity origin e
  linear := (1/7 : ℝ) • e.toLinearMap
  map_vadd' p v := by
    change corePoint origin+(1/7 : ℝ) • e (v+p)=
      (1/7 : ℝ) • e v+(corePoint origin+(1/7 : ℝ) • e p)
    rw [map_add,smul_add]
    abel

theorem unitSimilarity_image_segment (origin : GridPoint) (e : UnitSpace≃ₗᵢ[ℝ]UnitSpace)
    (a b : UnitSpace) : unitSimilarity origin e '' segment ℝ a b=
      segment ℝ (unitSimilarity origin e a) (unitSimilarity origin e b) :=
  image_segment ℝ (unitSimilarityAffine origin e) a b

/-- The literal two-half reference piece, retaining a possible source L corner. -/
def unitReferenceArc (straight : Prop) [Decidable straight] : Set UnitSpace :=
  segment ℝ (corePoint (0,0,0)) (corePoint (0,0,7)) ∪
    segment ℝ (corePoint (0,0,7)) (if straight then corePoint (0,0,14) else corePoint (0,7,7))

theorem iChildMap_reference_arc (j : Fin 49) :
    iChildMap j '' unitReferenceArc (UnitStraight iCoreVertices j)=unitArc iCoreVertices j := by
  have hseg (a b : UnitSpace) : iChildMap j '' segment ℝ a b=
      segment ℝ (iChildMap j a) (iChildMap j b) := unitSimilarity_image_segment _ _ _ _
  unfold unitReferenceArc
  rw [Set.image_union,hseg,hseg,iChildMap_start,iChildMap_middle]
  by_cases h : UnitStraight iCoreVertices j
  · simp only [h,ite_true,iChildMap_straight_end j h,unitArc]
  · simp only [h,ite_false,iChildMap_bent_end j h,unitArc]

theorem lChildMap_reference_arc (j : Fin 49) :
    lChildMap j '' unitReferenceArc (UnitStraight lCoreVertices j)=unitArc lCoreVertices j := by
  have hseg (a b : UnitSpace) : lChildMap j '' segment ℝ a b=
      segment ℝ (lChildMap j a) (lChildMap j b) := unitSimilarity_image_segment _ _ _ _
  unfold unitReferenceArc
  rw [Set.image_union,hseg,hseg,lChildMap_start,lChildMap_middle]
  by_cases h : UnitStraight lCoreVertices j
  · simp only [h,ite_true,lChildMap_straight_end j h,unitArc]
  · simp only [h,ite_false,lChildMap_bent_end j h,unitArc]

end RicciVerification.Grushin.Wu
end
