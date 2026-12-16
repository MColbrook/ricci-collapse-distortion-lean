module

public import RicciVerification.GrushinRoundPairScaling

/-! The same actual cap comparison constant works inside every closed
source child, including both filled seams and the axis. No whole-map
quarter equivariance is assumed: bent child inputs are quarter-turned. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidBottom_quarter (t : Fin 4) (q : roundSolidCylinder) :
    quarterRoundSolidHomeomorph t (roundSolidBottom q)=
      roundSolidBottom (quarterRoundSolidHomeomorph t q) := by
  apply Subtype.ext
  simp only [quarterRoundSolidHomeomorph_apply,roundSolidBottom_apply,
    quarterInput_joinCrossHeight,crossCoordinates_quarterInput]

 theorem roundSolidTop_quarter (t : Fin 4) (q : roundSolidCylinder) :
    quarterRoundSolidHomeomorph t (roundSolidTop q)=
      roundSolidTop (quarterRoundSolidHomeomorph t q) := by
  apply Subtype.ext
  simp only [quarterRoundSolidHomeomorph_apply,roundSolidTop_apply,
    quarterInput_joinCrossHeight,crossCoordinates_quarterInput]

 theorem roundSolidPairBounds_mono {K L : ℝ} (hKL : K≤L) {k : Bool} {q p : roundSolidCylinder}
    (h : RoundSolidPairBounds K k q p) : RoundSolidPairBounds L k q p := by
  constructor
  · have hm := mul_le_mul_of_nonneg_right hKL (mul_nonneg (roundSolidPairWeight_nonneg q p)
      (sq_nonneg (dist (roundSolidLimit k q) (roundSolidLimit k p))))
    unfold RoundSolidPairBounds at h
    change _≤_
    nlinarith only [h.1,hm]
  · exact h.2.trans (mul_le_mul_of_nonneg_right hKL (sq_nonneg (dist (q : UnitSpace) (p : UnitSpace))))

 theorem roundSolidPairBounds_symm {K : ℝ} {k : Bool} {q p : roundSolidCylinder}
    (h : RoundSolidPairBounds K k q p) : RoundSolidPairBounds K k p q := by
  have hw : roundSolidPairWeight p q=roundSolidPairWeight q p := by
    unfold roundSolidPairWeight
    rw [dist_comm (p : UnitSpace) (q : UnitSpace),add_comm ‖crossCoordinates (p : UnitSpace)‖]
  unfold RoundSolidPairBounds at h ⊢
  rwa [hw,dist_comm (p : UnitSpace) (q : UnitSpace),dist_comm (roundSolidLimit k p) (roundSolidLimit k q)]

 theorem roundSolidLimit_child_cap_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(j : Fin 49)(q p : roundSolidCylinder),
      ((p : UnitSpace) 2=0 ∨ (p : UnitSpace) 2=1) →
        RoundSolidPairBounds K k (roundSolidSourceChild j q) (roundSolidSourceChild j p) := by
  obtain ⟨K,hK,h⟩ := roundSolidLimit_cap_pair_bounds
  refine ⟨K,hK,?_⟩
  intro k j q p hp
  apply roundSolidPairBounds_sourceChild K k j q p
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    exact h false q p hp
  · simp only [hs,ite_false]
    apply h true
    simpa only [quarterRoundSolidHomeomorph_apply,quarterInput_height] using hp

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidBottom_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidTop_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidPairBounds_mono
#print axioms RicciVerification.Grushin.Wu.roundSolidPairBounds_symm
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_child_cap_pair_bounds
