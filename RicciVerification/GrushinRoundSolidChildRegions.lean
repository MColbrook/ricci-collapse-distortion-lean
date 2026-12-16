module

public import RicciVerification.GrushinRoundRefineCoherence
public import RicciVerification.GrushinFiniteGlue

/-! Explicit finite CLOSED cover of the whole solid source: its annular
leaf and all49 closed inner source children. Each child has its actual
continuous affine inverse, including the axis and every cap. This pays
coordinate/topological data for a separate refinement-pasting argument. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidLeafRegion : Set roundSolidCylinder := {q | (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖}

 def roundSolidChildRegion (j : Fin 49) : Set roundSolidCylinder :=
    {q | ‖crossCoordinates (q : UnitSpace)‖≤1/49 ∧ 49*(q : UnitSpace) 2∈Icc (j.val : ℝ) ((j.val : ℝ)+1)}

 theorem roundSolidLeafRegion_closed : IsClosed roundSolidLeafRegion := by
  have hc : Continuous (fun q : roundSolidCylinder => ‖crossCoordinates (q : UnitSpace)‖) :=
    (continuous_crossCoordinates.comp continuous_subtype_val).norm
  exact isClosed_le continuous_const hc

 theorem roundSolidChildRegion_closed (j : Fin 49) : IsClosed (roundSolidChildRegion j) := by
  have hc : Continuous (fun q : roundSolidCylinder => ‖crossCoordinates (q : UnitSpace)‖) :=
    (continuous_crossCoordinates.comp continuous_subtype_val).norm
  have hz : Continuous (fun q : roundSolidCylinder => (49 : ℝ)*(q : UnitSpace) 2) :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)
  exact (isClosed_le hc continuous_const).inter (isClosed_Icc.preimage hz)

 theorem continuous_roundSolidSourceChild (j : Fin 49) : Continuous (roundSolidSourceChild j) := by
  have hc : Continuous (fun q : roundSolidCylinder => roundSourceChildMap j (q : UnitSpace)) := by
    unfold roundSourceChildMap joinCrossHeight crossCoordinates
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  exact hc.subtype_mk _

 theorem roundSolidSourceChild_mem_region (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidSourceChild j q∈roundSolidChildRegion j := by
  refine ⟨roundSolidSourceChild_inner_bound j q,?_,?_⟩
  · change (j.val : ℝ)≤49*(((j.val : ℝ)+(q : UnitSpace) 2)/49)
    linarith only [q.property.2.1]
  · change 49*(((j.val : ℝ)+(q : UnitSpace) 2)/49)≤(j.val : ℝ)+1
    linarith only [q.property.2.2]

 def roundSolidChildRegionInverse (j : Fin 49) (w : roundSolidChildRegion j) : roundSolidCylinder :=
    ⟨joinCrossHeight ((49 : ℝ) • crossCoordinates (w.val : UnitSpace))
      (49*(w.val : UnitSpace) 2-(j.val : ℝ)),by
      constructor
      · rw [crossCoordinates_joinCrossHeight]
        exact roundSolidCap_scaled_norm _ w.property.1
      · change 49*(w.val : UnitSpace) 2-(j.val : ℝ)∈Icc (0 : ℝ) 1
        constructor <;> linarith only [w.property.2.1,w.property.2.2]⟩

 theorem continuous_roundSolidChildRegionInverse (j : Fin 49) : Continuous (roundSolidChildRegionInverse j) := by
  unfold roundSolidChildRegionInverse
  apply Continuous.subtype_mk
  unfold joinCrossHeight crossCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

 theorem roundSolidChildRegionInverse_left (j : Fin 49) (q : roundSolidCylinder) :
    roundSolidChildRegionInverse j ⟨roundSolidSourceChild j q,roundSolidSourceChild_mem_region j q⟩=q := by
  apply Subtype.ext
  change joinCrossHeight ((49 : ℝ) • crossCoordinates (roundSourceChildMap j (q : UnitSpace)))
    (49*(roundSourceChildMap j (q : UnitSpace)) 2-(j.val : ℝ))=(q : UnitSpace)
  rw [roundSourceChildMap_cross,roundSourceChildMap_height,smul_smul]
  norm_num only [show (49 : ℝ)*(1/49)=1 by norm_num,one_smul]
  have hz : 49*(((j.val : ℝ)+(q : UnitSpace) 2)/49)-(j.val : ℝ)=(q : UnitSpace) 2 := by ring
  rw [hz]
  exact joinCrossHeight_crossCoordinates (q : UnitSpace)

 theorem roundSolidChildRegionInverse_right (j : Fin 49) (w : roundSolidChildRegion j) :
    roundSolidSourceChild j (roundSolidChildRegionInverse j w)=w.val := by
  apply Subtype.ext
  change roundSourceChildMap j (joinCrossHeight ((49 : ℝ) • crossCoordinates (w.val : UnitSpace))
    (49*(w.val : UnitSpace) 2-(j.val : ℝ)))=(w.val : UnitSpace)
  unfold roundSourceChildMap
  rw [crossCoordinates_joinCrossHeight,smul_smul]
  norm_num only [show (1/49 : ℝ)*49=1 by norm_num,one_smul]
  change joinCrossHeight (crossCoordinates (w.val : UnitSpace))
    (((j.val : ℝ)+(49*(w.val : UnitSpace) 2-(j.val : ℝ)))/49)=(w.val : UnitSpace)
  have hz : ((j.val : ℝ)+(49*(w.val : UnitSpace) 2-(j.val : ℝ)))/49=(w.val : UnitSpace) 2 := by ring
  rw [hz]
  exact joinCrossHeight_crossCoordinates (w.val : UnitSpace)

 def roundSolidChildRegionHomeomorph (j : Fin 49) : roundSolidCylinder≃ₜroundSolidChildRegion j where
  toFun q := ⟨roundSolidSourceChild j q,roundSolidSourceChild_mem_region j q⟩
  invFun := roundSolidChildRegionInverse j
  left_inv := roundSolidChildRegionInverse_left j
  right_inv w := Subtype.ext (roundSolidChildRegionInverse_right j w)
  continuous_toFun := (continuous_roundSolidSourceChild j).subtype_mk _
  continuous_invFun := continuous_roundSolidChildRegionInverse j

 theorem roundSolidChildRegionHomeomorph_apply (j : Fin 49) (q : roundSolidCylinder) :
    (roundSolidChildRegionHomeomorph j q).val=roundSolidSourceChild j q := rfl

 theorem roundSolidChildRegionHomeomorph_symm_apply (j : Fin 49) (w : roundSolidChildRegion j) :
    (roundSolidChildRegionHomeomorph j).symm w=roundSolidChildRegionInverse j w := rfl

 def roundSolidCoverRegion : Option (Fin 49) → Set roundSolidCylinder
  | none => roundSolidLeafRegion
  | some j => roundSolidChildRegion j

 theorem roundSolidCoverRegion_closed (i : Option (Fin 49)) : IsClosed (roundSolidCoverRegion i) := by
  cases i with
  | none => exact roundSolidLeafRegion_closed
  | some j => exact roundSolidChildRegion_closed j

 theorem roundSolidCoverRegion_cover : ⋃i,roundSolidCoverRegion i=univ := by
  apply Set.iUnion_eq_univ_iff.mpr
  intro q
  by_cases hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
  · exact ⟨none,hr⟩
  · exact ⟨some (roundHeightCell (roundSolidLevel q)),⟨(lt_of_not_ge hr).le,roundHeightCell_bounds (roundSolidLevel q)⟩⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLeafRegion
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegion
#print axioms RicciVerification.Grushin.Wu.roundSolidLeafRegion_closed
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegion_closed
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidSourceChild
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_mem_region
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegionInverse
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidChildRegionInverse
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegionInverse_left
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegionInverse_right
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegionHomeomorph
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegionHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidChildRegionHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidCoverRegion
#print axioms RicciVerification.Grushin.Wu.roundSolidCoverRegion_closed
#print axioms RicciVerification.Grushin.Wu.roundSolidCoverRegion_cover
