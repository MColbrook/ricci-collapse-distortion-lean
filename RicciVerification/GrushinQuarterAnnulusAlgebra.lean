module

public import RicciVerification.GrushinMarkedAnnulus
public import RicciVerification.GrushinStripLipschitz

/-! Actual quarter-turn equivariance of the ORIGINAL marked round chart,
including its mandatory pi/4 corner rotation. This is a chart identity;
it does not assert quarter-equivariance of the asymmetric finite I shell.
All identities retain true Euclidean cross coordinates and original height. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def quarterCross (t : Fin 4) (x : CrossSpace) : CrossSpace :=
    WithLp.toLp 2 ![quarterX t (x 0) (x 1),quarterY t (x 0) (x 1)]

 theorem quarterCross_norm (t : Fin 4) (x : CrossSpace) : ‖quarterCross t x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  fin_cases t <;> norm_num [quarterCross,quarterX,quarterY] <;> ring

 theorem quarterCross_gauge (t : Fin 4) (x : CrossSpace) : crossGauge (quarterCross t x)=crossGauge x := by
  fin_cases t <;> simp [quarterCross,quarterX,quarterY,crossGauge,abs_neg,max_comm]

 theorem quarterCross_smul (t : Fin 4) (c : ℝ) (x : CrossSpace) :
    quarterCross t (c • x)=c • quarterCross t x := by
  ext k
  fin_cases t <;> fin_cases k <;> norm_num [quarterCross,quarterX,quarterY] <;> ring

 theorem cornerRotation_quarterCross (t : Fin 4) (x : CrossSpace) :
    cornerRotation (quarterCross t x)=quarterCross t (cornerRotation x) := by
  ext k
  fin_cases t <;> fin_cases k <;> norm_num [quarterCross,quarterX,quarterY,cornerRotation] <;> ring_nf <;> simp

 theorem roundToSquare_quarterCross (t : Fin 4) (x : CrossSpace) :
    roundToSquare (quarterCross t x)=quarterCross t (roundToSquare x) := by
  unfold roundToSquare
  rw [quarterCross_norm,quarterCross_gauge,quarterCross_smul]

 theorem markedCrossMap_quarterCross (t : Fin 4) (x : CrossSpace) :
    markedCrossMap (quarterCross t x)=quarterCross t (markedCrossMap x) := by
  unfold markedCrossMap
  rw [cornerRotation_quarterCross,roundToSquare_quarterCross]

 theorem quarterInput_joinCrossHeight (t : Fin 4) (x : CrossSpace) (z : ℝ) :
    quarterInput t (joinCrossHeight x z)=joinCrossHeight (quarterCross t x) z := by
  ext k
  fin_cases k <;> rfl

 theorem crossCoordinates_quarterInput (t : Fin 4) (q : UnitSpace) :
    crossCoordinates (quarterInput t q)=quarterCross t (crossCoordinates q) := by
  ext k
  fin_cases k <;> rfl

 theorem markedStraightAnnulusMap_quarterInput (t : Fin 4) (q : UnitSpace) :
    markedStraightAnnulusMap (quarterInput t q)=quarterInput t (markedStraightAnnulusMap q) := by
  change joinCrossHeight (markedCrossMap (crossCoordinates (quarterInput t q))) (7*q 2)=
    quarterInput t (joinCrossHeight (markedCrossMap (crossCoordinates q)) (7*q 2))
  rw [crossCoordinates_quarterInput,markedCrossMap_quarterCross,quarterInput_joinCrossHeight]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.quarterCross
#print axioms RicciVerification.Grushin.Wu.quarterCross_norm
#print axioms RicciVerification.Grushin.Wu.quarterCross_gauge
#print axioms RicciVerification.Grushin.Wu.quarterCross_smul
#print axioms RicciVerification.Grushin.Wu.cornerRotation_quarterCross
#print axioms RicciVerification.Grushin.Wu.roundToSquare_quarterCross
#print axioms RicciVerification.Grushin.Wu.markedCrossMap_quarterCross
#print axioms RicciVerification.Grushin.Wu.quarterInput_joinCrossHeight
#print axioms RicciVerification.Grushin.Wu.crossCoordinates_quarterInput
#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusMap_quarterInput
