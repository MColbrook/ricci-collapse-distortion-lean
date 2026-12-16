module

public import RicciVerification.VariableBergerDifferenceDerivative
import Mathlib.Tactic.Ring

/-! Actual scalar derivative of the shape bilinear form. No curvature
identity is an assumption; all derivatives use the captured round product
connection and the native Hopf form. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 200000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

def secondFormField {m : ℕ} (L M : ℝ → ℝ)
    (U Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) : ℝ :=
  L q.1 * referenceForm q (U q) (Y q) - L q.1 * ((U q).1 * (Y q).1) +
    (M q.1 - L q.1) * (eta q (U q) * eta q (Y q))

theorem secondFormField_eq_K {m : ℕ} (L M : ℝ → ℝ)
    (U Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) :
    secondFormField L M U Y q =
      BergerBaseCurvature.K (radialField q) (Xi q) (L q.1) (M q.1) (U q) (Y q) := by
  simp only [secondFormField, BergerBaseCurvature.K_apply, BergerBaseCurvature.H,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi,
    Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem secondFormField_mdifferentiableAt {m : ℕ} {L M : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M)
    {U Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hU : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))) q)
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q) :
    MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (secondFormField L M U Y) q := by
  have hLr := (contMDiff_radial_composition (m := m) hL).mdifferentiableAt (x := q) (by simp)
  have hMr := (contMDiff_radial_composition (m := m) hM).mdifferentiableAt (x := q) (by simp)
  exact ((hLr.mul (referenceForm_mdifferentiableAt hU hY)).sub
    (hLr.mul ((radial_mdifferentiableAt hU).mul (radial_mdifferentiableAt hY)))).add
      ((hMr.sub hLr).mul ((eta_mdifferentiableAt hU).mul (eta_mdifferentiableAt hY)))

theorem contMDiff_secondFormField {m : ℕ} {L M : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M)
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (secondFormField L M U Y) := by
  have hLr := contMDiff_radial_composition (m := m) hL
  have hMr := contMDiff_radial_composition (m := m) hM
  exact ((hLr.mul (contMDiff_referenceForm_field hU hY)).sub
    (hLr.mul ((contMDiff_radial_field_coefficient hU).mul
      (contMDiff_radial_field_coefficient hY)))).add
      ((hMr.sub hLr).mul ((contMDiff_eta_product_field hU).mul
        (contMDiff_eta_product_field hY)))

/-- Actual reference derivative of the second-form coefficients. -/
theorem secondFormField_deriv {m : ℕ} {L M : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M)
    {U Y : (q : Space m) → TangentSpace (model m) q} {q : Space m}
    (hU : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))) q)
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))) q)
    (u : TangentSpace (model m) q) :
    mvfderiv (model m) (secondFormField L M U Y) q u =
      BergerBaseCurvature.K (radialField q) (Xi q) (L q.1) (M q.1)
        (referenceConnection m U q u) (Y q) +
      BergerBaseCurvature.K (radialField q) (Xi q) (L q.1) (M q.1)
        (U q) (referenceConnection m Y q u) +
      BergerBaseCurvature.dK (radialField q) (Xi q) (Phi q).toLinearMap
        (L q.1) (M q.1) (deriv L q.1) (deriv M q.1) u (U q) (Y q) := by
  have hLr := (contMDiff_radial_composition (m := m) hL).mdifferentiableAt (x := q) (by simp)
  have hMr := (contMDiff_radial_composition (m := m) hM).mdifferentiableAt (x := q) (by simp)
  have hG := referenceForm_mdifferentiableAt hU hY
  have hRU := radial_mdifferentiableAt hU
  have hRY := radial_mdifferentiableAt hY
  have hEU := eta_mdifferentiableAt hU
  have hEY := eta_mdifferentiableAt hY
  have hD := hRU.mul hRY
  have hE := hEU.mul hEY
  have hML := hMr.sub hLr
  have hT1 := hLr.mul hG
  have hT2 := hLr.mul hD
  have hT3 := hML.mul hE
  change mvfderiv (model m)
    (fun y : Space m => L y.1 * referenceForm y (U y) (Y y) -
      L y.1 * ((U y).1 * (Y y).1) +
      (M y.1 - L y.1) * (eta y (U y) * eta y (Y y))) q u = _
  erw [mvfderiv_fun_add (hT1.sub hT2) hT3, mvfderiv_fun_sub hT1 hT2,
    mvfderiv_fun_mul hLr hG, mvfderiv_fun_mul hLr hD, mvfderiv_fun_mul hML hE,
    mvfderiv_fun_sub hMr hLr, mvfderiv_fun_mul hRU hRY, mvfderiv_fun_mul hEU hEY]
  simp only [add_apply, sub_apply, smul_apply]
  erw [radial_comp_mvfderiv L q u, radial_comp_mvfderiv M q u, referenceForm_deriv hU hY u,
    radial_deriv hU u, radial_deriv hY u, eta_deriv hU u, eta_deriv hY u]
  simp only [BergerBaseCurvature.K_apply, BergerBaseCurvature.H,
    BergerBaseCurvature.dK, ContinuousLinearMap.coe_coe,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi,
    Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end
end RicciVerification.VariableBerger
