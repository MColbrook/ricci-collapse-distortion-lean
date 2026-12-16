module

public import RicciVerification.GrushinRoundVerticalUpper

/-! Combine ACTUAL vertical upper and endpoint escape estimates. A zero
weight is handled by the actual source cap identity; otherwise a positive
weight is canceled in an exact squared inequality. No square root,
numerical approximation, or target-projection identity is assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem weighted_normal_sq_cancel (K L r s N d : ℝ) (hK : 0≤K) (hL : 0≤L)
    (hr : 0≤r) (hs : 0≤s) (hu : (r+s)*d^2≤K*s^2) (hl : s^2≤L*(r+s)*N^2)
    (hz : r+s=0 → d=0) : d^2≤(K*L)*N^2 := by
  by_cases hw : r+s=0
  · rw [hz hw]
    simpa only [zero_pow (by decide : 2≠0)] using mul_nonneg (mul_nonneg hK hL) (sq_nonneg N)
  · have hp : 0<r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hw)
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      (r+s)*d^2≤K*s^2 := hu
      _≤K*(L*(r+s)*N^2) := mul_le_mul_of_nonneg_left hl hK
      _=(r+s)*((K*L)*N^2) := by ring

 theorem roundSolidLimit_cap_normal_comparison :
    ∃B : ℝ,1≤B ∧ ∀(k : Bool)(q : roundSolidCylinder),
      ((dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))^2≤B*(roundSolidLimit k q 2)^2) ∧
      ((dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤
        B*(curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2) := by
  obtain ⟨C,hC,hv⟩ := roundSolidLimit_vertical_caps_upper
  obtain ⟨D,hD,he⟩ := roundSolidLimit_endpoint_escape
  let K : ℝ := 4000000*(C : ℝ)^2
  let L : ℝ := 196*(D : ℝ)^2
  have hC2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) (by exact_mod_cast hC : (2 : ℝ)≤(C : ℝ)) 2
  have hD2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) (by exact_mod_cast hD : (2 : ℝ)≤(D : ℝ)) 2
  have hK1 : (1 : ℝ)≤K := by dsimp [K];nlinarith only [hC2]
  have hL1 : (1 : ℝ)≤L := by dsimp [L];nlinarith only [hD2]
  have hK0 : 0≤K := (by norm_num : (0 : ℝ)≤1).trans hK1
  have hL0 : 0≤L := (by norm_num : (0 : ℝ)≤1).trans hL1
  have hB1 : (1 : ℝ)≤K*L := by
    have h := mul_le_mul hK1 hL1 (by norm_num : (0 : ℝ)≤1) hK0
    simpa only [mul_one] using h
  refine ⟨K*L,hB1,?_⟩
  intro k q
  constructor
  · apply weighted_normal_sq_cancel K L ‖crossCoordinates (q : UnitSpace)‖ ((q : UnitSpace) 2)
      (roundSolidLimit k q 2) (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))
      hK0 hL0 (norm_nonneg _) q.property.2.1
    · exact (hv k q).1
    · exact (he k q).1
    · intro hw
      have ht : (q : UnitSpace) 2=0 := by linarith only [hw,norm_nonneg (crossCoordinates (q : UnitSpace)),q.property.2.1]
      have hB := (roundSolidBottom_eq_self_iff q).2 ht
      simp only [hB,dist_self]
  · apply weighted_normal_sq_cancel K L ‖crossCoordinates (q : UnitSpace)‖ (1-(q : UnitSpace) 2)
      (curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))
      (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))
      hK0 hL0 (norm_nonneg _) (sub_nonneg.mpr q.property.2.2)
    · exact (hv k q).2
    · exact (he k q).2
    · intro hw
      have ht : (q : UnitSpace) 2=1 := by
        linarith only [hw,norm_nonneg (crossCoordinates (q : UnitSpace)),q.property.2.2]
      have hT := (roundSolidTop_eq_self_iff q).2 ht
      simp only [hT,dist_self]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.weighted_normal_sq_cancel
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_normal_comparison
