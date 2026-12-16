module

public import RicciVerification.GrushinRoundLeafInnerLower
public import RicciVerification.GrushinRoundLeafInnerUpper

/-! One actual common constant pays all nonrecursive pair cases: a
finite source leaf against ANY solid point, and any two distinct children.
Same-child recursion is kept separate and has no weakened boundary premise. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_leaf_inner_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
      ‖crossCoordinates (p : UnitSpace)‖≤1/49 → RoundSolidPairBounds K k q p := by
  obtain ⟨A,hA,hl⟩ := roundSolidLimit_leaf_inner_lower
  obtain ⟨U,_hU,hu⟩ := roundSolidLimit_leaf_inner_upper
  let K := max A U
  have hAK : A≤K := le_max_left _ _
  have hUK : U≤K := le_max_right _ _
  refine ⟨K,hA.trans hAK,?_⟩
  intro k q p hq hp
  constructor
  · have hm := mul_le_mul_of_nonneg_right hAK (mul_nonneg (roundSolidPairWeight_nonneg q p)
      (sq_nonneg (dist (roundSolidLimit k q) (roundSolidLimit k p))))
    change _≤_
    nlinarith only [hl k q p hq hp,hm]
  · exact (hu k q p hq hp).trans (mul_le_mul_of_nonneg_right hUK (sq_nonneg (dist (q : UnitSpace) (p : UnitSpace))))

 theorem roundSolidLimit_leaf_against_solid_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ → RoundSolidPairBounds K k q p := by
  obtain ⟨A,hA,hLeaf⟩ := roundSolidLimit_leaf_pair_bounds
  obtain ⟨B,_hB,hMixed⟩ := roundSolidLimit_leaf_inner_pair_bounds
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro k q p hq
  by_cases hp : (1/49 : ℝ)≤‖crossCoordinates (p : UnitSpace)‖
  · exact roundSolidPairBounds_mono (le_max_left A B) (hLeaf k q p hq hp)
  · exact roundSolidPairBounds_mono (le_max_right A B) (hMixed k q p hq (lt_of_not_ge hp).le)

 theorem roundSolidLimit_pair_terminal_cases :
    ∃K : ℝ,1≤K ∧
      (∀(k : Bool)(q p : roundSolidCylinder),(1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
        RoundSolidPairBounds K k q p) ∧
      (∀(k : Bool)(i j : Fin 49)(q p : roundSolidCylinder),i≠j →
        RoundSolidPairBounds K k (roundSolidSourceChild i q) (roundSolidSourceChild j p)) := by
  obtain ⟨A,hA,hLeaf⟩ := roundSolidLimit_leaf_against_solid_bounds
  obtain ⟨B,_hB,hDistinct⟩ := roundSolidLimit_distinct_child_pair_bounds
  refine ⟨max A B,hA.trans (le_max_left _ _),?_,?_⟩
  · intro k q p hq
    exact roundSolidPairBounds_mono (le_max_left A B) (hLeaf k q p hq)
  · intro k i j q p hij
    exact roundSolidPairBounds_mono (le_max_right A B) (hDistinct k i j q p hij)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_inner_pair_bounds
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_against_solid_bounds
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_pair_terminal_cases
