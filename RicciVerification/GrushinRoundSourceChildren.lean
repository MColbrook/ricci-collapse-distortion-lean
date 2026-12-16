module

public import RicciVerification.GrushinQuarterMarkedSourceCoordinates
public import RicciVerification.GrushinQuarterComposition

/-! Actual isotropic round source children, scale1/49, with the original
longitudinal interval labels. This differs from target scale1/7. Exact
outer-child points are actual parent inner-annulus parameters; both height
endpoints are included, and no physical output height is identified here. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSourceChildMap (j : Fin 49) (q : UnitSpace) : UnitSpace :=
    joinCrossHeight ((1/49 : ℝ) • crossCoordinates q) (((j.val : ℝ)+q 2)/49)

 theorem roundSourceChildMap_cross (j : Fin 49) (q : UnitSpace) :
    crossCoordinates (roundSourceChildMap j q)=(1/49 : ℝ) • crossCoordinates q :=
    crossCoordinates_joinCrossHeight _ _

 theorem roundSourceChildMap_height (j : Fin 49) (q : UnitSpace) :
    roundSourceChildMap j q 2=((j.val : ℝ)+q 2)/49 := rfl

 theorem roundSourceChildMap_dist (j : Fin 49) (q w : UnitSpace) :
    dist (roundSourceChildMap j q) (roundSourceChildMap j w)=(1/49 : ℝ)*dist q w := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  simp only [dist_eq_norm,mul_pow,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [roundSourceChildMap,crossCoordinates,joinCrossHeight]
  ring

 theorem roundSourceChildMap_quarter (t : Fin 4) (j : Fin 49) (q : UnitSpace) :
    roundSourceChildMap j (quarterInput t q)=quarterInput t (roundSourceChildMap j q) := by
  unfold roundSourceChildMap
  rw [crossCoordinates_quarterInput,quarterInput_height,quarterInput_joinCrossHeight,quarterCross_smul]

 theorem roundSourceChildMap_solid_bounds (j : Fin 49) {q : UnitSpace}
    (hr : ‖crossCoordinates q‖≤1) (hz : q 2∈Icc (0 : ℝ) 1) :
    ‖crossCoordinates (roundSourceChildMap j q)‖≤1/49 ∧ roundSourceChildMap j q 2∈Icc (0 : ℝ) 1 := by
  have hj0 : (0 : ℝ)≤(j.val : ℝ) := by positivity
  have hj1 : (j.val : ℝ)≤48 := by exact_mod_cast (show j.val≤48 by omega)
  rw [roundSourceChildMap_cross,roundSourceChildMap_height,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ)<1/49)]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hr,hz.1,hz.2,hj0,hj1]

 def roundSourceChildOriginalHeight (j : Fin 49) (s : AngularContractionTime) : HorizontalLevel :=
    ⟨((j.val : ℝ)+(s : ℝ))/7,by
      have hj0 : (0 : ℝ)≤(j.val : ℝ) := by positivity
      have hj1 : (j.val : ℝ)≤48 := by exact_mod_cast (show j.val≤48 by omega)
      constructor <;> linarith only [s.property.1,s.property.2,hj0,hj1]⟩

 theorem roundSourceChildOriginalHeight_formula (j : Fin 49) (s : AngularContractionTime) :
    (roundSourceChildOriginalHeight j s : ℝ)=((j.val : ℝ)+(s : ℝ))/7 := rfl

 def roundOuterCylinderParameter (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) : roundAnnulusCylinder :=
    ⟨joinCrossHeight (θ : CrossSpace) (s : ℝ),by
      constructor
      · rw [crossCoordinates_joinCrossHeight]
        change ‖(θ : CrossSpace)‖∈Icc (1/49 : ℝ) 1
        rw [mem_sphere_zero_iff_norm.mp θ.property]
        norm_num
      · exact s.property⟩

 theorem roundOuterCylinderParameter_apply (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    (roundOuterCylinderParameter s θ : UnitSpace)=joinCrossHeight (θ : CrossSpace) (s : ℝ) := rfl

 def roundSourceChildBoundaryParameter (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) : roundAnnulusCylinder :=
    iRoundShellSourceParameter ((⟨0,by norm_num⟩,θ),roundSourceChildOriginalHeight j s)

 theorem roundSourceChildBoundaryParameter_apply (j : Fin 49) (s : AngularContractionTime)
    (θ : sphere (0 : CrossSpace) 1) :
    (roundSourceChildBoundaryParameter j s θ : UnitSpace)=roundSourceChildMap j (roundOuterCylinderParameter s θ : UnitSpace) := by
  change iRoundShellSourcePoint ((⟨0,by norm_num⟩,θ),roundSourceChildOriginalHeight j s)=
    roundSourceChildMap j (joinCrossHeight (θ : CrossSpace) (s : ℝ))
  rw [iRoundShellSourcePoint_inner]
  change joinCrossHeight ((1/49 : ℝ) • (θ : CrossSpace)) ((((j.val : ℝ)+(s : ℝ))/7)/7)=
    joinCrossHeight ((1/49 : ℝ) • (θ : CrossSpace)) (((j.val : ℝ)+(s : ℝ))/49)
  congr 1
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_cross
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_height
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_dist
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_quarter
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_solid_bounds
#print axioms RicciVerification.Grushin.Wu.roundSourceChildOriginalHeight
#print axioms RicciVerification.Grushin.Wu.roundSourceChildOriginalHeight_formula
#print axioms RicciVerification.Grushin.Wu.roundOuterCylinderParameter
#print axioms RicciVerification.Grushin.Wu.roundOuterCylinderParameter_apply
#print axioms RicciVerification.Grushin.Wu.roundSourceChildBoundaryParameter
#print axioms RicciVerification.Grushin.Wu.roundSourceChildBoundaryParameter_apply
