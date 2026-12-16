module

public import RicciVerification.GrushinRoundLateralPairBounds
public import RicciVerification.GrushinRoundDistinctChildBounds

/-! One actual bound against the entire source boundary, inherited
by every closed child with the exact unchanged homogeneous constant.
Together with distinct-child control this pays any inner-solid pair
whose second point is on the global radius1/49 interface. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidLimit_boundary_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      (‖crossCoordinates (p : UnitSpace)‖=1 ∨ (p : UnitSpace) 2=0 ∨ (p : UnitSpace) 2=1) →
        RoundSolidPairBounds K k q p := by
  obtain ⟨A,hA,hCap⟩ := roundSolidLimit_cap_pair_bounds
  obtain ⟨B,_hB,hSide⟩ := roundSolidLimit_lateral_pair_bounds
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro k q p hp
  rcases hp with hs | hc
  · exact roundSolidPairBounds_mono (le_max_right A B) (hSide k q p hs)
  · exact roundSolidPairBounds_mono (le_max_left A B) (hCap k q p hc)

 theorem roundSolidLimit_child_boundary_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(j : Fin 49)(q p : roundSolidCylinder),
      (‖crossCoordinates (p : UnitSpace)‖=1 ∨ (p : UnitSpace) 2=0 ∨ (p : UnitSpace) 2=1) →
        RoundSolidPairBounds K k (roundSolidSourceChild j q) (roundSolidSourceChild j p) := by
  obtain ⟨K,hK,h⟩ := roundSolidLimit_boundary_pair_bounds
  refine ⟨K,hK,?_⟩
  intro k j q p hp
  apply roundSolidPairBounds_sourceChild K k j q p
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    exact h false q p hp
  · simp only [hs,ite_false]
    apply h true
    simpa only [quarterRoundSolidHomeomorph_cross_norm,quarterRoundSolidHomeomorph_apply,quarterInput_height,
      crossCoordinates_quarterInput,quarterCross_norm] using hp

 theorem roundSolidLimit_inner_interface_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      ‖crossCoordinates (q : UnitSpace)‖≤1/49 →
      ‖crossCoordinates (p : UnitSpace)‖=(1/49 : ℝ) → RoundSolidPairBounds K k q p := by
  obtain ⟨A,hA,hBoundary⟩ := roundSolidLimit_child_boundary_pair_bounds
  obtain ⟨B,_hB,hDistinct⟩ := roundSolidLimit_distinct_child_pair_bounds
  let K := max A B
  refine ⟨K,hA.trans (le_max_left A B),?_⟩
  intro k q p hq hp
  let i := roundHeightCell (roundSolidLevel q)
  let j := roundHeightCell (roundSolidLevel p)
  let q' := roundSolidChildPreimage q hq
  let p' := roundSolidChildPreimage p hp.le
  have hqe : roundSolidSourceChild i q'=q := roundSolidSourceChild_preimage q hq
  have hpe : roundSolidSourceChild j p'=p := roundSolidSourceChild_preimage p hp.le
  have hpNorm : ‖crossCoordinates (p' : UnitSpace)‖=1 := by
    rw [roundSolidChildPreimage_cross_norm,hp]
    norm_num
  have H : RoundSolidPairBounds K k (roundSolidSourceChild i q') (roundSolidSourceChild j p') := by
    by_cases hij : i=j
    · have hh := roundSolidPairBounds_mono (le_max_left A B) (hBoundary k i q' p' (Or.inl hpNorm))
      simpa only [hij] using hh
    · exact roundSolidPairBounds_mono (le_max_right A B) (hDistinct k i j q' p' hij)
  simpa only [hqe,hpe] using H

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_boundary_pair_bounds
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_child_boundary_pair_bounds
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_inner_interface_pair_bounds
