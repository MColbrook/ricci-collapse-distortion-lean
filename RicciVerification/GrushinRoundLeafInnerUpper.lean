module

public import RicciVerification.GrushinRoundBoundaryPairBounds
public import RicciVerification.GrushinRoundInterfaceProjection

/-! Actual upper bound between a finite-shell point and any inner
point. A same-height source projection onto radius1/49 gives legs<=e,2e.
Actual finite forward control and the proved inner-interface upper bound
then supply the target triangle. No target projection is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_leaf_inner_upper :
    ∃U : ℝ,1≤U ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
      ‖crossCoordinates (p : UnitSpace)‖≤1/49 →
      roundSolidPairWeight q p*(dist (roundSolidLimit k q) (roundSolidLimit k p))^2≤
        U*(dist (q : UnitSpace) (p : UnitSpace))^2 := by
  obtain ⟨C,_hC,hFinite⟩ := roundSolidLimit_leaf_bilateral_uniform
  obtain ⟨K,hK,hInterface⟩ := roundSolidLimit_inner_interface_pair_bounds
  have hK0 : 0≤K := by linarith only [hK]
  let U : ℝ := 10000*((C : ℝ)^2+K+1)
  refine ⟨U,by dsimp [U];nlinarith only [sq_nonneg (C : ℝ),hK],?_⟩
  intro k q p hq hp
  let z := roundSolidInterfaceProjection q hq
  let e := dist (q : UnitSpace) (p : UnitSpace)
  let E := dist (roundSolidLimit k q) (roundSolidLimit k p)
  let R := roundSolidPairWeight q p
  have hz : ‖crossCoordinates (z : UnitSpace)‖=(1/49 : ℝ) := roundSolidInterfaceProjection_cross_norm q hq
  have hlegs := roundSolidInterfaceProjection_legs q p hq hp
  have hFiniteQZ := (hFinite k q z hq hz.ge).1
  have hqz : dist (roundSolidLimit k q) (roundSolidLimit k z)≤(C : ℝ)*e := by
    have hm := mul_le_mul_of_nonneg_left hlegs.1 C.coe_nonneg
    exact hFiniteQZ.trans hm
  have hqzSq := pow_le_pow_left₀ dist_nonneg hqz 2
  have hpz := (hInterface k p z hp hz).2
  have hpzSourceSq := pow_le_pow_left₀ dist_nonneg hlegs.2 2
  have hW49 : (1 : ℝ)≤49*roundSolidPairWeight p z := by
    unfold roundSolidPairWeight
    rw [hz]
    linarith only [norm_nonneg (crossCoordinates (p : UnitSpace)),dist_nonneg (x:=(p : UnitSpace)) (y:=(z : UnitSpace))]
  have hmW := mul_le_mul_of_nonneg_right hW49 (sq_nonneg (dist (roundSolidLimit k p) (roundSolidLimit k z)))
  have hmSource := mul_le_mul_of_nonneg_left hpzSourceSq hK0
  have hpzSq : (dist (roundSolidLimit k p) (roundSolidLimit k z))^2≤196*K*e^2 := by
    nlinarith only [hpz,hmW,hmSource]
  have htri : E≤dist (roundSolidLimit k q) (roundSolidLimit k z)+dist (roundSolidLimit k p) (roundSolidLimit k z) := by
    have h := dist_triangle (roundSolidLimit k q) (roundSolidLimit k z) (roundSolidLimit k p)
    rw [dist_comm (roundSolidLimit k z) (roundSolidLimit k p)] at h
    exact h
  have hESq := (sq_le_sq₀ (dist_nonneg : 0≤E) (by positivity)).2 htri
  have hplain : E^2≤2*((C : ℝ)^2+196*K)*e^2 := by
    nlinarith only [hESq,hqzSq,hpzSq,
      sq_nonneg (dist (roundSolidLimit k q) (roundSolidLimit k z)-dist (roundSolidLimit k p) (roundSolidLimit k z))]
  have hR0 : 0≤R := roundSolidPairWeight_nonneg q p
  have hR5 : R≤5 := roundSolidPairWeight_le_five q p
  have hD0 : 0≤2*((C : ℝ)^2+196*K) := by positivity
  have hmR := mul_le_mul_of_nonneg_left hplain hR0
  have hRmax := mul_le_mul_of_nonneg_right hR5 (mul_nonneg hD0 (sq_nonneg e))
  have hcoef : 10*((C : ℝ)^2+196*K)≤U := by
    dsimp [U]
    nlinarith only [sq_nonneg (C : ℝ),hK]
  have hmU := mul_le_mul_of_nonneg_right hcoef (sq_nonneg e)
  change R*E^2≤U*e^2
  nlinarith only [hmR,hRmax,hmU]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_inner_upper
