module

public import RicciVerification.GrushinRoundBottomVerticalUpper
public import RicciVerification.GrushinRoundTopVerticalUpper

/-! One ACTUAL constant for both full-solid vertical-to-cap squared
upper estimates. The finite-forward hypotheses of the depth lemmas are
instantiated by the proved genuine finite I/L maps, before all inputs. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_vertical_caps_upper :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundSolidCylinder),
      ((‖crossCoordinates (q : UnitSpace)‖+(q : UnitSpace) 2)*
        (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidBottom q)))^2≤
          4000000*(C : ℝ)^2*((q : UnitSpace) 2)^2) ∧
      ((‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
        (dist (roundSolidLimit k q) (roundSolidLimit k (roundSolidTop q)))^2≤
          4000000*(C : ℝ)^2*(1-(q : UnitSpace) 2)^2) := by
  obtain ⟨C,hC,hf⟩ := roundSolidLimit_leaf_vertical_uniform
  refine ⟨C,hC,?_⟩
  intro k q
  constructor
  · exact roundSolidLimit_bottom_upper_uniform_sq C (by exact_mod_cast hC)
      (fun b p hr => (hf b p hr).1) k q
  · exact roundSolidLimit_top_upper_uniform_sq C (by exact_mod_cast hC)
      (fun b p hr => (hf b p hr).2) k q

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_vertical_caps_upper
