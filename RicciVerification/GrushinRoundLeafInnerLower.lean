module

public import RicciVerification.GrushinRoundBoundaryPairBounds

/-! Actual lower pair bound between a finite-shell point and ANY inner
solid point. The controlled target path yields a true radius1/49 interface
preimage. Finite inversion controls one source leg, and the proved inner
interface bound controls the other. All constants precede all inputs. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_leaf_inner_lower :
    ∃A : ℝ,1≤A ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
      ‖crossCoordinates (p : UnitSpace)‖≤1/49 →
      (dist (q : UnitSpace) (p : UnitSpace))^2≤A*roundSolidPairWeight q p*
        (dist (roundSolidLimit k q) (roundSolidLimit k p))^2 := by
  obtain ⟨C,_hC,hFinite⟩ := roundSolidLimit_leaf_bilateral_uniform
  obtain ⟨K,hK,hInterface⟩ := roundSolidLimit_inner_interface_pair_bounds
  have hK0 : 0≤K := by linarith only [hK]
  let A : ℝ := 10000000000*((C : ℝ)^2+K+1)
  refine ⟨A,by dsimp [A];nlinarith only [sq_nonneg (C : ℝ),hK],?_⟩
  intro k q p hq hp
  let e := dist (q : UnitSpace) (p : UnitSpace)
  let E := dist (roundSolidLimit k q) (roundSolidLimit k p)
  let R := roundSolidPairWeight q p
  have hR0 : 0≤R := roundSolidPairWeight_nonneg q p
  have hR49 : (1 : ℝ)≤49*R := by
    dsimp [R,roundSolidPairWeight]
    linarith only [hq,norm_nonneg (crossCoordinates (p : UnitSpace)),dist_nonneg (x:=(q : UnitSpace)) (y:=(p : UnitSpace))]
  have hqShell : roundSolidLimit k q∈closure (roundPrototypeParent k\roundPrototypeThickCore k) := by
    rw [roundSolidLimit_leaf k q hq]
    exact roundPrototypeShell_mem_closed_complement k _
  obtain ⟨v,hv,hdq,hdp⟩ := roundPrototypeParent_core_first_hit k (roundSolidLimit k q) (roundSolidLimit k p)
    (roundSolidLimit_mem k q) (roundSolidLimit_mem k p) hqShell (roundSolidLimit_inner_mem_core k p hp)
  obtain ⟨w,hwRadius,hw⟩ := roundSolidLimit_core_interface_preimage k v hv
  have hdqw : dist (roundSolidLimit k q) (roundSolidLimit k w)≤3180*E := by
    rw [hw,dist_comm (roundSolidLimit k q) v]
    exact hdq
  have hdpw : dist (roundSolidLimit k p) (roundSolidLimit k w)≤3180*E := by
    rw [hw,dist_comm (roundSolidLimit k p) v]
    exact hdp
  have hf := (hFinite k q w hq hwRadius.ge).2
  have hqw : dist (q : UnitSpace) (w : UnitSpace)≤(C : ℝ)*3180*E := by
    have hm := mul_le_mul_of_nonneg_left hdqw C.coe_nonneg
    nlinarith only [hf,hm]
  have hqwSq := pow_le_pow_left₀ dist_nonneg hqw 2
  have hPW := (hInterface k p w hp hwRadius).1
  have hPW0 := roundSolidPairWeight_nonneg p w
  have hPW5 := roundSolidPairWeight_le_five p w
  have hdpwSq := pow_le_pow_left₀ dist_nonneg hdpw 2
  have hmPW := mul_le_mul_of_nonneg_left hdpwSq (mul_nonneg hK0 hPW0)
  have hrPW := mul_le_mul_of_nonneg_right hPW5 (mul_nonneg hK0 (sq_nonneg (3180*E)))
  have hpwSq : (dist (p : UnitSpace) (w : UnitSpace))^2≤5*K*3180^2*E^2 := by
    nlinarith only [hPW,hmPW,hrPW]
  have htri : e≤dist (q : UnitSpace) (w : UnitSpace)+dist (p : UnitSpace) (w : UnitSpace) := by
    have h := dist_triangle (q : UnitSpace) (w : UnitSpace) (p : UnitSpace)
    rw [dist_comm (w : UnitSpace) (p : UnitSpace)] at h
    exact h
  have heSq := (sq_le_sq₀ (dist_nonneg : 0≤e) (by positivity)).2 htri
  have hplain : e^2≤2*3180^2*((C : ℝ)^2+5*K)*E^2 := by
    nlinarith only [heSq,hqwSq,hpwSq,
      sq_nonneg (dist (q : UnitSpace) (w : UnitSpace)-dist (p : UnitSpace) (w : UnitSpace))]
  have hD0 : 0≤2*3180^2*((C : ℝ)^2+5*K) := by positivity
  have hmR := mul_le_mul_of_nonneg_right hR49 (mul_nonneg hD0 (sq_nonneg E))
  have hcoef : 98*3180^2*((C : ℝ)^2+5*K)≤A := by
    dsimp [A]
    nlinarith only [sq_nonneg (C : ℝ),hK]
  have hmA := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hR0 (sq_nonneg E))
  change e^2≤A*R*E^2
  nlinarith only [hplain,hmR,hmA]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_inner_lower
