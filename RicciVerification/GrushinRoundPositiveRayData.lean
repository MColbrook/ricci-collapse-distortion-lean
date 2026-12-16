module

public import RicciVerification.GrushinRoundPositiveQuasiAlgebra
public import RicciVerification.GrushinCompletionEmbedding

/-! The explicit positive Grushin map evaluates the ACTUAL unbounded
construction on the squared-radius ray(u^2,0,z). Source identities use
literal Euclidean3 distance, and the coordinate formula is the existing
positive Grushin expression. No metric identification is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundPositiveRay (p : PositiveSpace) : UnitSpace := stripPoint ((p.1 : ℝ)^2) 0 p.2

 def roundPositiveMap (p : PositiveSpace) : UnitSpace := roundUnboundedMap (roundPositiveRay p)

 theorem roundPositiveRay_cross_norm (p : PositiveSpace) :
    ‖crossCoordinates (roundPositiveRay p)‖=(p.1 : ℝ)^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg (p.1 : ℝ))).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  norm_num [roundPositiveRay,stripPoint,crossCoordinates] <;> ring

 theorem roundPositiveRay_distance_sq (p q : PositiveSpace) :
    (dist (roundPositiveRay p) (roundPositiveRay q))^2=
      ((p.1 : ℝ)^2-(q.1 : ℝ)^2)^2+|p.2-q.2|^2 := by
  rw [sq_abs]
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [roundPositiveRay,stripPoint] <;> ring

 theorem roundPositiveRay_weight_pos (p q : PositiveSpace) :
    0<‖crossCoordinates (roundPositiveRay p)‖+‖crossCoordinates (roundPositiveRay q)‖+
      dist (roundPositiveRay p) (roundPositiveRay q) := by
  rw [roundPositiveRay_cross_norm,roundPositiveRay_cross_norm]
  have hp := pow_pos p.1.property 2
  nlinarith only [hp,sq_nonneg (q.1 : ℝ),dist_nonneg (x:=roundPositiveRay p) (y:=roundPositiveRay q)]

 theorem roundPositiveRay_quasidistance_source (p q : PositiveSpace) :
    ((‖crossCoordinates (roundPositiveRay p)‖+‖crossCoordinates (roundPositiveRay q)‖+
        dist (roundPositiveRay p) (roundPositiveRay q))*(coordinateQuasidistance p q)^2≤
      100*(dist (roundPositiveRay p) (roundPositiveRay q))^2) ∧
    ((dist (roundPositiveRay p) (roundPositiveRay q))^2≤
      100*(‖crossCoordinates (roundPositiveRay p)‖+‖crossCoordinates (roundPositiveRay q)‖+
        dist (roundPositiveRay p) (roundPositiveRay q))*(coordinateQuasidistance p q)^2) := by
  rw [roundPositiveRay_cross_norm,roundPositiveRay_cross_norm]
  simpa only [coordinateQuasidistance] using roundPositiveRay_quasidistance_sq (p.1 : ℝ) (q.1 : ℝ)
    |p.2-q.2| (dist (roundPositiveRay p) (roundPositiveRay q)) p.1.property q.1.property (abs_nonneg _)
    dist_nonneg (roundPositiveRay_distance_sq p q)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPositiveRay
#print axioms RicciVerification.Grushin.Wu.roundPositiveMap
#print axioms RicciVerification.Grushin.Wu.roundPositiveRay_cross_norm
#print axioms RicciVerification.Grushin.Wu.roundPositiveRay_distance_sq
#print axioms RicciVerification.Grushin.Wu.roundPositiveRay_weight_pos
#print axioms RicciVerification.Grushin.Wu.roundPositiveRay_quasidistance_source
