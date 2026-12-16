module

public import RicciVerification.L1CoherentModelProfiles
public import RicciVerification.L1UniformStoppingBudget
public import RicciVerification.L1CoronaScaleTransfer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual uniform corona profile and the original fourteen-radius endpoint.
Author: primary Codex AI. Reuses the separately credited actual common model
selection, complete-child stopping/owned angular packing, original critical
region decomposition, graph/Whitney budget and exact scale-transfer proof.
Canonical order, finite sums, casts and kernel arithmetic retain pinned
Lean/Mathlib Apache2 notices. No native trust supports any conclusion.
All parameters precede ALL cuts/centers/scales. Both the actual root mass and
the local graph/error profile are proved, then instantiated into the scale
transfer. The final critical box result retains exactly the ORIGINAL
SourceRegularThrough(A,C,14r) and actual box(2r), with no model, graph,
root-cost, local-profile, regularity-extension or NY premise.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1UniformMacroProfile
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentModelProfiles L1UniformCoronaParameters L1UniformStoppingBudget
open L1ActualCoronaStoppingPacking L1CoronaScaleTransfer
attribute [local instance] Classical.propDecidable
variable {C : ℕ}

def uniformProfileConstant (p : UniformParameters C 1) : ℝ :=
  profileCoefficient C*uniformStoppingConstant p

theorem uniformProfileConstant_pos (p : UniformParameters C 1) : 0<uniformProfileConstant p :=
  mul_pos (profileCoefficient_pos C) (uniformStoppingConstant_pos p)

theorem actual_macroWordProfileBound (p : UniformParameters C 1) :
    MacroWordProfileBound C (uniformOuterFactor p) p.cutoff p.lag (uniformProfileConstant p) := by
  intro A N a R T K hreg hR hcut hLag hT hN hK
  have h418 : 418*R≤N := (Nat.mul_le_mul_right R (uniformOuterFactor_bounds p).1).trans hN
  have hprofile := actual_local_profile_le_root_mass p A N a R T K hreg hT hK h418
  have hmass := uniform_top_mass_bound p A N a R T hreg hR hcut hLag hT hN
  have hm := mul_le_mul_of_nonneg_left hmass (profileCoefficient_pos C).le
  exact (hprofile.trans hm).trans_eq (by unfold uniformProfileConstant uniformStoppingConstant;ring)

theorem exists_uniform_critical_box_bound (C : ℕ) :
    ∃L : ℝ,0≤L ∧
      ∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),1≤r →
        SourceRegularThrough A C (14*r) →
          ‖localCutVerticalVector A (a • integerBox 2 (2*r)) (r^2)‖≤L*(r : ℝ)^5 := by
  obtain ⟨p⟩ := exists_uniform_parameters C (1 : ℝ) (by norm_num)
  exact macro_to_critical_box_endpoint (actual_macroWordProfileBound p)

end
end RicciVerification.L1UniformMacroProfile

#print axioms RicciVerification.L1UniformMacroProfile.uniformProfileConstant
#print axioms RicciVerification.L1UniformMacroProfile.uniformProfileConstant_pos
#print axioms RicciVerification.L1UniformMacroProfile.actual_macroWordProfileBound
#print axioms RicciVerification.L1UniformMacroProfile.exists_uniform_critical_box_bound
