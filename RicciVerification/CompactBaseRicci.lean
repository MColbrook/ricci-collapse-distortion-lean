module

public import RicciVerification.CompactBaseRicciCoefficients
import Mathlib.Tactic.Ring

/-! Full genuine Ricci tensor of the exact compact positive-meridian base.
The already checked varying-Berger computation and local isometry supply
its curvature; the normalized entries are actual compact warp derivatives.
-/

@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] hopfDimension

theorem globalBaseMetric_ricciTensor {S : ℝ} {m : ℕ} (hS : 0 < S)
    (q : VariableBerger.Space m) (u v : TangentSpace (VariableBerger.model m) q) :
    (globalBaseMetric S m hS).ricciTensor q u v =
      meridianRadialExpression m 0 S q.1 * u.1 * v.1 +
      meridianHorizontalExpression m 0 S q.1 * globalHorizontalWeight S q.1 *
        (VariableBerger.referenceForm q u v - u.1*v.1 - VariableBerger.eta q u*VariableBerger.eta q v) +
      meridianCentralExpression m 0 S q.1 * globalVerticalWeight S q.1 *
        VariableBerger.eta q u*VariableBerger.eta q v := by
  rw [globalBaseMetric, VariableBerger.riemannianMetric_ricciTensor]
  change baseRicciRadial m S q.1 * u.1*v.1 +
      baseRicciHorizontal m S q.1 *
        (VariableBerger.referenceForm q u v - u.1*v.1 - VariableBerger.eta q u*VariableBerger.eta q v) +
      baseRicciCentral m S q.1 * VariableBerger.eta q u*VariableBerger.eta q v = _
  have hH := (div_eq_iff (globalHorizontalWeight_pos hS q.1).ne').mp
    (baseRicciHorizontal_normalized hS m q.1)
  have hV := (div_eq_iff (globalVerticalWeight_pos hS q.1).ne').mp
    (baseRicciCentral_normalized hS m q.1)
  rw [baseRicciRadial_eq hS, hH, hV]

def baseRicciMeridianForm {S : ℝ} {m : ℕ} (a : OpenBase S m)
    (u v : TangentSpace (openBaseModel m) a) : ℝ :=
  meridianRadialExpression m 0 S a.1 * u.1*v.1 +
  meridianHorizontalExpression m 0 S a.1 * globalHorizontalWeight S a.1 *
    hopfHorizontalForm a.2 u.2 v.2 +
  meridianCentralExpression m 0 S a.1 * globalVerticalWeight S a.1 *
    hopfOneForm a.2 u.2 * hopfOneForm a.2 v.2

/-- Actual compact base Ricci tensor, with every mixed component included. -/
theorem baseMetric_ricciTensor {S : ℝ} {m : ℕ} (hS : 0 < S) (a : OpenBase S m)
    (u v : TangentSpace (openBaseModel m) a) :
    (baseMetric S m hS).ricciTensor a u v = baseRicciMeridianForm a u v := by
  rw [ricciTensor_openBase_to_global hS, baseInclusion_mfderiv, baseInclusion_mfderiv,
    globalBaseMetric_ricciTensor hS]
  unfold baseRicciMeridianForm
  simp only [VariableBerger.referenceForm_apply, VariableBerger.eta_apply,
    baseInclusion, Hopf.eta_eq_compact, Hopf.roundForm_apply,
    hopfHorizontalForm, Hopf.inclusionTangent, hopfInclusionTangent]
  ring

#print axioms baseRicciRadial_eq
#print axioms baseRicciHorizontal_normalized
#print axioms baseRicciCentral_normalized
#print axioms globalBaseMetric_ricciTensor
#print axioms baseMetric_ricciTensor

end
end RicciVerification.Compact
