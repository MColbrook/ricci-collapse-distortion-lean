module

public import RicciVerification.GrushinRoundCoreInterface
public import RicciVerification.GrushinRoundLeafPairBounds

/-! Actual weighted pair bounds against EVERY point of the lateral
source boundary. The inner-point lower estimate uses a controlled path
inside the actual parent, its first closed-core hit, and the genuine
finite inverse at radius exactly1/49. No full-map boundary surjectivity
or full-map injectivity is a premise. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_lateral_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q z : roundSolidCylinder),
      ‖crossCoordinates (z : UnitSpace)‖=1 → RoundSolidPairBounds K k q z := by
  obtain ⟨C,_hC,hFinite⟩ := roundSolidLimit_leaf_bilateral_uniform
  let K : ℝ := 10000+100*((C : ℝ)*3180)^2
  have hK10000 : (10000 : ℝ)≤K := by dsimp [K];nlinarith only [sq_nonneg ((C : ℝ)*3180)]
  have hKC : 5*(C : ℝ)^2≤K := by dsimp [K];nlinarith only [sq_nonneg (C : ℝ)]
  have hKlarge : 100*((C : ℝ)*3180)^2≤K := by dsimp [K];linarith
  refine ⟨K,(by norm_num : (1 : ℝ)≤10000).trans hK10000,?_⟩
  intro k q z hz
  have hzLeaf : (1/49 : ℝ)≤‖crossCoordinates (z : UnitSpace)‖ := by rw [hz];norm_num
  let e := dist (q : UnitSpace) (z : UnitSpace)
  let E := dist (roundSolidLimit k q) (roundSolidLimit k z)
  let R := roundSolidPairWeight q z
  have he0 : 0≤e := dist_nonneg
  have hE0 : 0≤E := dist_nonneg
  have hR0 : 0≤R := roundSolidPairWeight_nonneg q z
  have hR1 : (1 : ℝ)≤R := by
    dsimp [R,roundSolidPairWeight]
    rw [hz]
    linarith only [norm_nonneg (crossCoordinates (q : UnitSpace)),he0]
  have hR5 : R≤5 := roundSolidPairWeight_le_five q z
  have he3 : e≤3 := roundSolidCylinder_dist_le_three q z
  have hE28 : E≤28 := roundSolidLimit_dist_le_twenty_eight k q z
  change e^2≤K*R*E^2 ∧ R*E^2≤K*e^2
  by_cases hqLeaf : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
  · have hb := hFinite k q z hqLeaf hzLeaf
    have hfsq := pow_le_pow_left₀ dist_nonneg hb.1 2
    have hisq := pow_le_pow_left₀ dist_nonneg hb.2 2
    have hcE0 := mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg E)
    have hce0 := mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg e)
    constructor
    · have hm := mul_le_mul_of_nonneg_right hR1 hcE0
      have hcK : (C : ℝ)^2≤K := by nlinarith only [hKC,sq_nonneg (C : ℝ)]
      have hmK := mul_le_mul_of_nonneg_right hcK (mul_nonneg hR0 (sq_nonneg E))
      nlinarith only [hisq,hm,hmK]
    · have hm := mul_le_mul_of_nonneg_left hfsq hR0
      have hr := mul_le_mul_of_nonneg_right hR5 hce0
      have hmK := mul_le_mul_of_nonneg_right hKC (sq_nonneg e)
      nlinarith only [hm,hr,hmK]
  · have hqInner : ‖crossCoordinates (q : UnitSpace)‖≤1/49 := (lt_of_not_ge hqLeaf).le
    have heGap : (48/49 : ℝ)≤e := by
      have h := roundSolid_cross_norm_le_norm_add_dist z q
      rw [hz,dist_comm (z : UnitSpace) (q : UnitSpace)] at h
      linarith only [h,hqInner]
    have hzShell : roundSolidLimit k z∈closure (roundPrototypeParent k\roundPrototypeThickCore k) := by
      rw [roundSolidLimit_leaf k z hzLeaf]
      exact roundPrototypeShell_mem_closed_complement k _
    obtain ⟨v,hv,hdz,_hdq⟩ := roundPrototypeParent_core_first_hit k (roundSolidLimit k z) (roundSolidLimit k q)
      (roundSolidLimit_mem k z) (roundSolidLimit_mem k q) hzShell (roundSolidLimit_inner_mem_core k q hqInner)
    obtain ⟨w,hwRadius,hw⟩ := roundSolidLimit_core_interface_preimage k v hv
    have hwLeaf : (1/49 : ℝ)≤‖crossCoordinates (w : UnitSpace)‖ := hwRadius.ge
    have hb := (hFinite k z w hzLeaf hwLeaf).2
    have hzw : (48/49 : ℝ)≤dist (z : UnitSpace) (w : UnitSpace) := by
      have h := roundSolid_cross_norm_le_norm_add_dist z w
      rw [hz,hwRadius] at h
      linarith only [h]
    have hd : dist (roundSolidLimit k z) (roundSolidLimit k w)≤3180*E := by
      calc
        _=dist v (roundSolidLimit k z) := by rw [hw,dist_comm]
        _≤3180*dist (roundSolidLimit k z) (roundSolidLimit k q) := hdz
        _=3180*E := by rw [dist_comm] <;> rfl
    have hgap : (48/49 : ℝ)≤((C : ℝ)*3180)*E := by
      have hm := mul_le_mul_of_nonneg_left hd C.coe_nonneg
      nlinarith only [hzw,hb,hm]
    constructor
    · have hgapSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤48/49) hgap 2
      have heSq := pow_le_pow_left₀ he0 he3 2
      have hmR := mul_le_mul_of_nonneg_right hR1
        (mul_nonneg (sq_nonneg ((C : ℝ)*3180)) (sq_nonneg E))
      have hmK := mul_le_mul_of_nonneg_right hKlarge (mul_nonneg hR0 (sq_nonneg E))
      nlinarith only [hgapSq,heSq,hmR,hmK]
    · have heSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤48/49) heGap 2
      have hESq := pow_le_pow_left₀ hE0 hE28 2
      have hm := mul_le_mul_of_nonneg_left hESq hR0
      have hmK := mul_le_mul_of_nonneg_right hK10000 (sq_nonneg e)
      nlinarith only [heSq,hm,hR5,hmK]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_lateral_pair_bounds
