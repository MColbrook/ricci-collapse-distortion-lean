module

public import RicciVerification.GrushinRoundPositiveRayData

/-! The concrete positive-half-plane map is bilipschitz for the ACTUAL
Grushin Riemannian distance. Existing unconditional coordinate-distance
bounds are reused; local metric instances are explicitly the original
positiveMetricSpace, not the product coordinate metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

local instance positiveRayMetric : MetricSpace PositiveSpace := positiveMetricSpace
local instance positiveRayPseudoMetric : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance positiveRayPseudoEMetric : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance positiveRayUniform : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

 theorem roundPositiveMap_quasidistance_sq :
    ∃K : ℝ,1≤K ∧ ∀p q : PositiveSpace,
      ((coordinateQuasidistance p q)^2≤100*K*(dist (roundPositiveMap p) (roundPositiveMap q))^2) ∧
      ((dist (roundPositiveMap p) (roundPositiveMap q))^2≤100*K*(coordinateQuasidistance p q)^2) := by
  obtain ⟨K,hK,hH⟩ := roundUnboundedMap_all_pair_bounds
  have hK0 : 0≤K := by linarith only [hK]
  refine ⟨K,hK,?_⟩
  intro p q
  have hR := roundPositiveRay_weight_pos p q
  have hs := roundPositiveRay_quasidistance_source p q
  have ht := hH (roundPositiveRay p) (roundPositiveRay q)
  constructor
  · apply (mul_le_mul_iff_right₀ hR).mp
    change _≤_
    dsimp [roundPositiveMap]
    nlinarith only [hs.1,ht.1]
  · apply (mul_le_mul_iff_right₀ hR).mp
    change _≤_
    dsimp [roundPositiveMap]
    have hm := mul_le_mul_of_nonneg_left hs.2 hK0
    nlinarith only [ht.2,hm]

 theorem roundPositiveMap_metric_bilateral :
    ∃C : NNReal,1≤C ∧ ∀p q : PositiveSpace,
      (dist p q≤(C : ℝ)*dist (roundPositiveMap p) (roundPositiveMap q)) ∧
      (dist (roundPositiveMap p) (roundPositiveMap q)≤(C : ℝ)*dist p q) := by
  obtain ⟨K,hK,h⟩ := roundPositiveMap_quasidistance_sq
  have hK0 : 0≤K := by linarith only [hK]
  let C : NNReal := ⟨900*K+1,by linarith only [hK]⟩
  have hC : (1 : NNReal)≤C := by change (1 : ℝ)≤900*K+1;linarith only [hK]
  have hC2 : 900*K≤(C : ℝ)^2 := by
    change 900*K≤(900*K+1)^2
    nlinarith only [sq_nonneg (900*K),hK]
  refine ⟨C,hC,?_⟩
  intro p q
  have hm := coordinateQuasidistance_bounds p q
  have hQ0 : 0≤coordinateQuasidistance p q := by
    have hd : 0≤dist p q := dist_nonneg
    nlinarith only [hm.2,hd]
  have hQd : coordinateQuasidistance p q≤3*dist p q := by linarith only [hm.1]
  have hQsq := pow_le_pow_left₀ hQ0 hQd 2
  have hdsq := pow_le_pow_left₀ (dist_nonneg : 0≤dist p q) hm.2 2
  have hdLower : (dist p q)^2≤900*K*(dist (roundPositiveMap p) (roundPositiveMap q))^2 := by
    nlinarith only [hdsq,(h p q).1]
  have hELower : (dist (roundPositiveMap p) (roundPositiveMap q))^2≤900*K*(dist p q)^2 := by
    have hp := mul_le_mul_of_nonneg_left hQsq (mul_nonneg (by norm_num : (0 : ℝ)≤100) hK0)
    nlinarith only [(h p q).2,hp]
  constructor
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg C.coe_nonneg dist_nonneg)).mp
    have hp := mul_le_mul_of_nonneg_right hC2 (sq_nonneg (dist (roundPositiveMap p) (roundPositiveMap q)))
    nlinarith only [hdLower,hp]
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg C.coe_nonneg dist_nonneg)).mp
    have hp := mul_le_mul_of_nonneg_right hC2 (sq_nonneg (dist p q))
    nlinarith only [hELower,hp]

 theorem roundPositiveMap_metric_lipschitz :
    ∃C : NNReal,1≤C ∧ LipschitzWith C roundPositiveMap ∧
      ∀p q : PositiveSpace,dist p q≤(C : ℝ)*dist (roundPositiveMap p) (roundPositiveMap q) := by
  obtain ⟨C,hC,h⟩ := roundPositiveMap_metric_bilateral
  exact ⟨C,hC,LipschitzWith.of_dist_le_mul (fun p q => (h p q).2),fun p q => (h p q).1⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPositiveMap_quasidistance_sq
#print axioms RicciVerification.Grushin.Wu.roundPositiveMap_metric_bilateral
#print axioms RicciVerification.Grushin.Wu.roundPositiveMap_metric_lipschitz
