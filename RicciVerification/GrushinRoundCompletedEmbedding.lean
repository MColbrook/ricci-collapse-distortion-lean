module

public import RicciVerification.GrushinRoundPositiveEmbedding

/-! A concrete bilipschitz embedding of the ACTUAL Grushin metric
completion into literal Euclidean3. The previously proved completion
extension preserves both positive metric bounds. Its concrete positive
input map was constructed above; no Euclidean embedding is a premise. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

local instance completedRayPositiveMetric : MetricSpace PositiveSpace := positiveMetricSpace
local instance completedRayPositivePseudoMetric : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance completedRayPositivePseudoEMetric : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance completedRayPositiveUniform : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

 def roundGrushinMap : HalfPlane → UnitSpace := completionEmbedding roundPositiveMap

 theorem roundGrushinMap_coe (p : PositiveSpace) : roundGrushinMap (toHalfPlane p)=roundPositiveMap p := by
  obtain ⟨C,_hC,hLip,_hInv⟩ := roundPositiveMap_metric_lipschitz
  exact completionEmbedding_coe hLip p

 theorem roundGrushinMap_metric_bilateral :
    ∃C : NNReal,1≤C ∧ ∀x y : HalfPlane,
      (dist x y≤(C : ℝ)*dist (roundGrushinMap x) (roundGrushinMap y)) ∧
      (dist (roundGrushinMap x) (roundGrushinMap y)≤(C : ℝ)*dist x y) := by
  obtain ⟨C,hC,hLip,hInv⟩ := roundPositiveMap_metric_lipschitz
  have hc : (1 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
  have hCp : 0<(C : ℝ) := by linarith only [hc]
  have hLow : ∀p q : PositiveSpace,(C : ℝ)⁻¹*dist p q≤dist (roundPositiveMap p) (roundPositiveMap q) := by
    intro p q
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hCp).mpr (by nlinarith only [hInv p q])
  refine ⟨C,hC,?_⟩
  intro x y
  have hl := completionEmbedding_lower hLip hLow x y
  have hm := mul_le_mul_of_nonneg_left hl C.coe_nonneg
  rw [←mul_assoc,mul_inv_cancel₀ hCp.ne',one_mul] at hm
  exact ⟨hm,(completionEmbedding_lipschitz hLip).dist_le_mul x y⟩

 theorem roundGrushinMap_injective : Function.Injective roundGrushinMap := by
  obtain ⟨C,hC,hLip,hInv⟩ := roundPositiveMap_metric_lipschitz
  have hc : (1 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
  have hCp : 0<(C : ℝ) := by linarith only [hc]
  apply completionEmbedding_injective hLip (inv_pos.mpr hCp)
  intro p q
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hCp).mpr (by nlinarith only [hInv p q])

 theorem roundGrushin_euclidean_three_embedding :
    ∃D : ℝ,1≤D ∧ ∃f : HalfPlane → EuclideanSpace ℝ (Fin 3),
      Function.Injective f ∧ ∀x y : HalfPlane,
        dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤D*dist x y := by
  obtain ⟨C,hC,h⟩ := roundGrushinMap_metric_bilateral
  have hc : (1 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
  have hD := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤1) hc 2
  let f : HalfPlane → UnitSpace := fun x => (C : ℝ) • roundGrushinMap x
  have hf : ∀x y : HalfPlane,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤(C : ℝ)^2*dist x y := by
    intro x y
    have hs : dist (f x) (f y)=(C : ℝ)*dist (roundGrushinMap x) (roundGrushinMap y) := by
      change dist ((C : ℝ) • roundGrushinMap x) ((C : ℝ) • roundGrushinMap y)=_
      rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg C.coe_nonneg,dist_eq_norm]
    rw [hs]
    refine ⟨(h x y).1,?_⟩
    have hm := mul_le_mul_of_nonneg_left (h x y).2 C.coe_nonneg
    nlinarith only [hm]
  refine ⟨(C : ℝ)^2,by simpa only [one_pow] using hD,f,?_,hf⟩
  intro x y he
  have hd := (hf x y).1
  rw [he,dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundGrushinMap
#print axioms RicciVerification.Grushin.Wu.roundGrushinMap_coe
#print axioms RicciVerification.Grushin.Wu.roundGrushinMap_metric_bilateral
#print axioms RicciVerification.Grushin.Wu.roundGrushinMap_injective
#print axioms RicciVerification.Grushin.Wu.roundGrushin_euclidean_three_embedding
