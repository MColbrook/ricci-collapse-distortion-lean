module

public import RicciVerification.GrushinRoundPairCoarseGeometry

/-! Genuine forward and inverse finite-shell bounds with one actual
constant before both prototypes. Both finite-leaf inputs may lie on the
closed radial boundary. The resulting weighted pair estimate is proved
only when both source radii are at least1/49. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundPrototypeShell_bilateral_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q p : roundAnnulusCylinder),
      (dist (roundPrototypeShell k q) (roundPrototypeShell k p)≤(C : ℝ)*dist (q : UnitSpace) (p : UnitSpace)) ∧
      (dist (q : UnitSpace) (p : UnitSpace)≤(C : ℝ)*dist (roundPrototypeShell k q) (roundPrototypeShell k p)) := by
  obtain ⟨A,hA,hf⟩ := roundPrototypeShell_forward_uniform
  obtain ⟨B,_hB,hi⟩ := roundPrototypeShell_inverse_uniform
  let C : NNReal := max A B
  have hAC : (A : ℝ)≤(C : ℝ) := by exact_mod_cast (le_max_left A B)
  have hBC : (B : ℝ)≤(C : ℝ) := by exact_mod_cast (le_max_right A B)
  refine ⟨C,hA.trans (le_max_left A B),?_⟩
  intro k q p
  exact ⟨(hf k q p).trans (mul_le_mul_of_nonneg_right hAC dist_nonneg),
    (hi k q p).trans (mul_le_mul_of_nonneg_right hBC dist_nonneg)⟩

 theorem roundSolidLimit_leaf_bilateral_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
      (1/49 : ℝ)≤‖crossCoordinates (p : UnitSpace)‖ →
      (dist (roundSolidLimit k q) (roundSolidLimit k p)≤(C : ℝ)*dist (q : UnitSpace) (p : UnitSpace)) ∧
      (dist (q : UnitSpace) (p : UnitSpace)≤(C : ℝ)*dist (roundSolidLimit k q) (roundSolidLimit k p)) := by
  obtain ⟨C,hC,h⟩ := roundPrototypeShell_bilateral_uniform
  refine ⟨C,hC,?_⟩
  intro k q p hq hp
  rw [roundSolidLimit_leaf k q hq,roundSolidLimit_leaf k p hp]
  exact h k (roundSolidAsAnnulus q hq) (roundSolidAsAnnulus p hp)

 theorem roundSolidLimit_leaf_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
      (1/49 : ℝ)≤‖crossCoordinates (p : UnitSpace)‖ → RoundSolidPairBounds K k q p := by
  obtain ⟨C,hC,h⟩ := roundSolidLimit_leaf_bilateral_uniform
  have hc : (2 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
  have hcSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) hc 2
  refine ⟨49*(C : ℝ)^2,by nlinarith only [hcSq],?_⟩
  intro k q p hq hp
  have hb := h k q p hq hp
  have hfSq := pow_le_pow_left₀ dist_nonneg hb.1 2
  have hiSq := pow_le_pow_left₀ dist_nonneg hb.2 2
  have hR0 := roundSolidPairWeight_nonneg q p
  have hR5 := roundSolidPairWeight_le_five q p
  have hR49 : (1 : ℝ)≤49*roundSolidPairWeight q p := by
    unfold roundSolidPairWeight
    linarith only [hq,norm_nonneg (crossCoordinates (p : UnitSpace)),dist_nonneg (x:=(q : UnitSpace)) (y:=(p : UnitSpace))]
  constructor
  · have hm := mul_le_mul_of_nonneg_right hR49
      (mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg (dist (roundSolidLimit k q) (roundSolidLimit k p))))
    change _≤_
    nlinarith only [hiSq,hm]
  · have hm := mul_le_mul_of_nonneg_left hfSq hR0
    have hr := mul_le_mul_of_nonneg_right hR5
      (mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg (dist (q : UnitSpace) (p : UnitSpace))))
    change _≤_
    nlinarith only [hm,hr,mul_nonneg (sq_nonneg (C : ℝ)) (sq_nonneg (dist (q : UnitSpace) (p : UnitSpace)))]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_bilateral_uniform
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_bilateral_uniform
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_pair_bounds
