module

public import RicciVerification.GrushinRoundPairBoundaryChildren

/-! Endpoint height and actual image-to-cap estimates transported to
all49 closed children. Reference normals include the actual target
rotation and parent kind; their factor1/7 is retained. One pair of
constants precedes all prototypes, children and inputs. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidLimit_child_endpoint_bounds :
    ∃L B : ℝ,1≤L ∧ 1≤B ∧ ∀(k : Bool)(j : Fin 49)(q : roundSolidCylinder),
      ((((q : UnitSpace) 2)/49)^2≤
        L*(‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖+((q : UnitSpace) 2)/49)*
          (curveEntry (roundSolidChildReference roundSolidLimit k j q)/7)^2) ∧
      (((1-(q : UnitSpace) 2)/49)^2≤
        L*(‖crossCoordinates (roundSolidSourceChild j q : UnitSpace)‖+(1-(q : UnitSpace) 2)/49)*
          (curveExit (curveChildKind (roundPrototypeCurveKind k) j)
            (roundSolidChildReference roundSolidLimit k j q)/7)^2) ∧
      ((dist (roundSolidLimit k (roundSolidSourceChild j q))
        (roundSolidLimit k (roundSolidSourceChild j (roundSolidBottom q)) ))^2≤
        B*(curveEntry (roundSolidChildReference roundSolidLimit k j q)/7)^2) ∧
      ((dist (roundSolidLimit k (roundSolidSourceChild j q))
        (roundSolidLimit k (roundSolidSourceChild j (roundSolidTop q)) ))^2≤
        B*(curveExit (curveChildKind (roundPrototypeCurveKind k) j)
          (roundSolidChildReference roundSolidLimit k j q)/7)^2) := by
  obtain ⟨C,hC,he⟩ := roundSolidLimit_endpoint_escape
  obtain ⟨B,hB,hn⟩ := roundSolidLimit_cap_normal_comparison
  let L : ℝ := 196*(C : ℝ)^2
  have hc : (2 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
  have hL : (1 : ℝ)≤L := by dsimp [L];nlinarith only [sq_nonneg ((C : ℝ)-2),hc]
  refine ⟨L,B,hL,hB,?_⟩
  intro k j q
  rw [roundSolidSourceChild_cross_norm,roundSolidChildReference_entry,roundSolidChildReference_exit,
    roundSolidLimit_child_pair_dist,roundSolidLimit_child_pair_dist]
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true]
    have h₁ := (he false q).1
    have h₂ := (he false q).2
    have h₃ := (hn false q).1
    have h₄ := (hn false q).2
    change _≤L*_*_ at h₁ h₂
    change _≤_*(7-roundSolidLimit false q 2)^2 at h₄
    change _≤L*_*(7-roundSolidLimit false q 2)^2 at h₂
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [h₁,h₂,h₃,h₄]
  · simp only [hs,ite_false]
    have h₁ := (he true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)).1
    have h₂ := (he true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)).2
    have h₃ := (hn true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)).1
    have h₄ := (hn true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)).2
    rw [quarterRoundSolidHomeomorph_cross_norm,quarterRoundSolidHomeomorph_apply,quarterInput_height] at h₁ h₂
    rw [←roundSolidBottom_quarter] at h₃
    rw [←roundSolidTop_quarter] at h₄
    change _≤L*_*_ at h₁ h₂
    change _≤_*(7/2-roundSolidLimit true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q) 1)^2 at h₄
    change _≤L*_*(7/2-roundSolidLimit true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q) 1)^2 at h₂
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [h₁,h₂,h₃,h₄]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_child_endpoint_bounds
