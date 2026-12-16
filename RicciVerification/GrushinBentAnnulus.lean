module

public import RicciVerification.GrushinMarkedAnnulus

/-! Four genuine marked bent-standard-annulus parameterizations.
They use the checked explicit source bend, π/4 rotation and four quarter
turns. Exact marked outer edges and source involutions are retained.
The target here is the bend of the standard rectangular annulus, not the
physical 49-child-core complement; that ambient extension remains separate. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem squareAnnulusCylinder_subset_iBlock : squareAnnulusCylinder⊆iBlock := by
  rw [squareAnnulusCylinder_eq_source]
  exact Set.sdiff_subset

def bentStandardAnnulus : Set UnitSpace := lBend '' squareAnnulusCylinder

theorem bentStandardAnnulus_subset_lBlock : bentStandardAnnulus⊆lBlock := by
  rintro q ⟨x,hx,rfl⟩
  exact lBend_mem_lBlock (squareAnnulusCylinder_subset_iBlock hx)

theorem lUnbend_mem_squareAnnulus {q : UnitSpace} (hq : q∈bentStandardAnnulus) :
    lUnbend q∈squareAnnulusCylinder := by
  obtain ⟨x,hx,rfl⟩ := hq
  rw [lUnbend_lBend (squareAnnulusCylinder_subset_iBlock hx)]
  exact hx

/-- The actual explicit I/L bend restricted to the complete standard annulus. -/
def lBendAnnulusHomeomorph : squareAnnulusCylinder≃ₜbentStandardAnnulus where
  toFun q := ⟨lBend q,Set.mem_image_of_mem _ q.property⟩
  invFun q := ⟨lUnbend q,lUnbend_mem_squareAnnulus q.property⟩
  left_inv q := Subtype.ext (lUnbend_lBend (squareAnnulusCylinder_subset_iBlock q.property))
  right_inv q := Subtype.ext (lBend_lUnbend (bentStandardAnnulus_subset_lBlock q.property))
  continuous_toFun := (continuous_lBend.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun q : bentStandardAnnulus =>
        (⟨(q : UnitSpace),bentStandardAnnulus_subset_lBlock q.property⟩ : lBlock)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_lUnbend_restrict.comp hc).subtype_mk _

theorem lBendAnnulusHomeomorph_bilipschitz (q q' : squareAnnulusCylinder) :
    dist (lBendAnnulusHomeomorph q) (lBendAnnulusHomeomorph q') ≤ 212*dist q q' ∧
      dist q q' ≤ 212*dist (lBendAnnulusHomeomorph q) (lBendAnnulusHomeomorph q') := by
  exact lBlockHomeomorph_bilipschitz ⟨q,squareAnnulusCylinder_subset_iBlock q.property⟩
    ⟨q',squareAnnulusCylinder_subset_iBlock q'.property⟩

theorem quarterInput_cross_norm (k : Fin 4) (q : UnitSpace) :
    ‖crossCoordinates (quarterInput k q)‖=‖crossCoordinates q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  fin_cases k <;> norm_num [crossCoordinates,quarterInput,quarterX,quarterY] <;> ring

theorem quarterInput_mem_roundAnnulusCylinder (k : Fin 4) (q : UnitSpace) :
    q∈roundAnnulusCylinder ↔ quarterInput k q∈roundAnnulusCylinder := by
  change (‖crossCoordinates q‖∈Icc (1/49 : ℝ) 1 ∧ q 2∈Icc (0 : ℝ) 1) ↔ _
  simp only [roundAnnulusCylinder,roundCrossAnnulus,Set.mem_setOf_eq,quarterInput_cross_norm]
  rfl

def quarterAnnulusHomeomorph (k : Fin 4) : roundAnnulusCylinder≃ₜroundAnnulusCylinder :=
  (quarterHomeomorph k).subtype (quarterInput_mem_roundAnnulusCylinder k)

/-- Four actual marked bent standard-annulus maps, with no supplied extension hypothesis. -/
def bentBuildingHomeomorph (k : Fin 4) : roundAnnulusCylinder≃ₜbentStandardAnnulus :=
  ((quarterAnnulusHomeomorph k).trans markedStraightAnnulusHomeomorph).trans lBendAnnulusHomeomorph

def bentBuildingMap (k : Fin 4) (q : UnitSpace) : UnitSpace :=
  lBend (markedStraightAnnulusMap (quarterInput k q))

theorem bentBuildingHomeomorph_apply (k : Fin 4) (q : roundAnnulusCylinder) :
    (bentBuildingHomeomorph k q : UnitSpace)=bentBuildingMap k q := rfl

theorem bentBuildingHomeomorph_bilipschitz (k : Fin 4) (q q' : roundAnnulusCylinder) :
    dist (bentBuildingHomeomorph k q) (bentBuildingHomeomorph k q') ≤ 6360000*dist q q' ∧
      dist q q' ≤ 6360000*dist (bentBuildingHomeomorph k q) (bentBuildingHomeomorph k q') := by
  let x := quarterAnnulusHomeomorph k q
  let y := quarterAnnulusHomeomorph k q'
  have hm := markedStraightAnnulusHomeomorph_bilipschitz x y
  have hb := lBendAnnulusHomeomorph_bilipschitz (markedStraightAnnulusHomeomorph x)
    (markedStraightAnnulusHomeomorph y)
  have he : dist x y=dist q q' := quarterInput_dist k q q'
  rw [he] at hm
  change dist (lBendAnnulusHomeomorph (markedStraightAnnulusHomeomorph x))
      (lBendAnnulusHomeomorph (markedStraightAnnulusHomeomorph y)) ≤ 6360000*dist q q' ∧
    dist q q' ≤ 6360000*dist (lBendAnnulusHomeomorph (markedStraightAnnulusHomeomorph x))
      (lBendAnnulusHomeomorph (markedStraightAnnulusHomeomorph y))
  constructor <;> nlinarith [hm.1,hm.2,hb.1,hb.2]

theorem bentBuildingMap_reflection (k : Fin 4) (q : UnitSpace) :
    bentBuildingMap k (roundHeightReflection q)=lBlockReflection (bentBuildingMap k q) := by
  have hc : quarterInput k (roundHeightReflection q)=roundHeightReflection (quarterInput k q) := by
    ext r
    fin_cases r <;> rfl
  unfold bentBuildingMap
  rw [hc,markedStraightAnnulusMap_reflection,lBend_reflection]

def sourceMarkedLine (k : Fin 4) : Set UnitSpace :=
  {q | ∃t∈Icc (0 : ℝ) 1,q=joinCrossHeight (cardinalPoint k) t}

theorem sourceMarkedLine_subset_roundAnnulus (k : Fin 4) : sourceMarkedLine k⊆roundAnnulusCylinder := by
  rintro q ⟨t,ht,rfl⟩
  refine ⟨?_,ht⟩
  change ‖crossCoordinates (joinCrossHeight (cardinalPoint k) t)‖∈Icc (1/49 : ℝ) 1
  rw [crossCoordinates_joinCrossHeight,cardinalPoint_norm]
  norm_num

theorem quarterInput_cardinal_zero (k : Fin 4) (t : ℝ) :
    quarterInput k (joinCrossHeight (cardinalPoint 0) t)=joinCrossHeight (cardinalPoint k) t := by
  ext r
  fin_cases k <;> fin_cases r <;> norm_num [quarterInput,quarterX,quarterY,joinCrossHeight,cardinalPoint]

theorem quarterInput_image_marked_zero (k : Fin 4) :
    quarterInput k '' sourceMarkedLine 0=sourceMarkedLine k := by
  ext q
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,quarterInput_cardinal_zero k t⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨joinCrossHeight (cardinalPoint 0) t,⟨t,ht,rfl⟩,quarterInput_cardinal_zero k t⟩

/-- The complete outer marked edge, including both endpoints, is mapped exactly. -/
theorem markedStraightAnnulusMap_image_line (k : Fin 4) :
    markedStraightAnnulusMap '' sourceMarkedLine k=
      straightBoundaryEdge (squareCorner k 0) (squareCorner k 1) := by
  ext q
  constructor
  · rintro ⟨x,⟨t,ht,rfl⟩,rfl⟩
    rw [markedStraightAnnulusMap_cardinal]
    refine ⟨rfl,rfl,?_,?_⟩
    · change 0 ≤ 7*t
      linarith [ht.1]
    · change 7*t ≤ 7
      linarith [ht.2]
  · intro hq
    have ht : q 2/7∈Icc (0 : ℝ) 1 := ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
    refine ⟨joinCrossHeight (cardinalPoint k) (q 2/7),⟨q 2/7,ht,rfl⟩,?_⟩
    rw [markedStraightAnnulusMap_cardinal]
    ext r
    fin_cases r
    · exact hq.1.symm
    · exact hq.2.1.symm
    · change 7*(q 2/7)=q 2
      ring

/-- The four actual source bent edges e1,...,e4 are the exact images of e. -/
theorem bentBuildingMap_image_marked_edge (k : Fin 4) :
    bentBuildingMap k '' sourceMarkedLine 0=bentBoundaryEdge (squareCorner k 0) (squareCorner k 1) := by
  have hx : squareCorner k 0∈Icc (-3 : ℝ) 3 := by fin_cases k <;> norm_num [squareCorner]
  have hy : squareCorner k 1∈Icc (-3 : ℝ) 3 := by fin_cases k <;> norm_num [squareCorner]
  change (lBend ∘ markedStraightAnnulusMap ∘ quarterInput k) '' sourceMarkedLine 0=_
  rw [Set.image_comp,Set.image_comp,quarterInput_image_marked_zero,markedStraightAnnulusMap_image_line]
  exact lBend_image_boundaryEdge hx hy

end RicciVerification.Grushin.Wu
end
