module

public import RicciVerification.VariableBergerPhi
public import RicciVerification.VariableBergerMetricDerivative
public import RicciVerification.BergerBaseCurvatureAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Actual reference covariant derivatives of the varying Berger
connection difference. Scalar coefficient derivatives and all Hopf derivatives
are calculated from the captured round product connection. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

local instance referenceConnectionSmooth (m : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (referenceConnection m) ∞ := by
  unfold referenceConnection
  infer_instance

theorem contMDiff_Xi_product (m : ℕ) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q : Space m => (⟨q, Xi q⟩ : TangentBundle (model m) (Space m))) := by
  convert! contMDiff_prodVectorField (TauCeti.contMDiff_tangentBundle_mk_const (0 : ℝ))
    (Hopf.contMDiff_Xi m) using 1
  · funext q
    simp [prodVectorField_pair, Xi, liftField]

theorem contMDiff_referenceForm_field {m : ℕ}
    {Y Z : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Z q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun q => referenceForm q (Y q) (Z q)) := by
  simpa only [referenceForm_eq_inner] using hY.inner_bundle hZ

theorem contMDiff_radial_field_coefficient {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun q => (Y q).1) := by
  simpa only [referenceForm_radial] using
    contMDiff_referenceForm_field (contMDiff_radial m) hY

theorem contMDiff_eta_product_field {m : ℕ}
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun q => eta q (Y q)) := by
  simpa only [referenceForm_Xi] using
    contMDiff_referenceForm_field (contMDiff_Xi_product m) hY

theorem contMDiff_radial_composition {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun q : Space m => f q.1) :=
  hf.contMDiff.comp contMDiff_fst

def shapeField {m : ℕ} (h k : ℝ → ℝ)
    (Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) :
    TangentSpace (model m) q :=
  BergerBaseCurvature.S (radialField q) (Xi q) (h q.1) (k q.1) (Y q)

theorem shapeField_apply {m : ℕ} (h k : ℝ → ℝ)
    (Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) :
    shapeField h k Y q = h q.1 • Y q - (h q.1 * (Y q).1) • radialField q +
      ((k q.1 - h q.1) * eta q (Y q)) • Xi q := by
  simp only [shapeField, BergerBaseCurvature.S, BergerBaseCurvature.Q,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, BergerBaseCurvature.pair_apply,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi]
  module

theorem contMDiff_shapeField {m : ℕ} {h k : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, shapeField h k Y q⟩ : TangentBundle (model m) (Space m))) := by
  have hhr := contMDiff_radial_composition (m := m) hh
  have hkr := contMDiff_radial_composition (m := m) hk
  have hR := contMDiff_radial_field_coefficient hY
  have hE := contMDiff_eta_product_field hY
  have ht := ((hhr.smul_section hY).sub_section
    ((hhr.mul hR).smul_section (contMDiff_radial m))).add_section
      (((hkr.sub hhr).mul hE).smul_section (contMDiff_Xi_product m))
  convert! ht using 1
  funext q
  rw [shapeField_apply]
  rfl

/-- Actual reference derivative of the shape endomorphism. -/
theorem referenceConnection_shapeField {m : ℕ} {h k : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    {Y : (q : Space m) → TangentSpace (model m) q}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (shapeField h k Y) q u =
      BergerBaseCurvature.S (radialField q) (Xi q) (h q.1) (k q.1)
        (referenceConnection m Y q u) +
      BergerBaseCurvature.dS (radialField q) (Xi q) (Phi q).toLinearMap
        (h q.1) (k q.1) (deriv h q.1) (deriv k q.1) u (Y q) := by
  have hy := hY.mdifferentiableAt (x := q) (by simp)
  have hr := (contMDiff_radial m).mdifferentiableAt (x := q) (by simp)
  have hx := (contMDiff_Xi_product m).mdifferentiableAt (x := q) (by simp)
  have hhr := (contMDiff_radial_composition (m := m) hh).mdifferentiableAt (x := q) (by simp)
  have hkr := (contMDiff_radial_composition (m := m) hk).mdifferentiableAt (x := q) (by simp)
  have hR := radial_mdifferentiableAt hy
  have hE := eta_mdifferentiableAt hy
  have hT1 := hhr.smul_section hy
  have hT2 := (hhr.mul hR).smul_section hr
  have hT3 := ((hkr.sub hhr).mul hE).smul_section hx
  have hfun : shapeField h k Y =
      ((fun y : Space m => h y.1) • Y -
        (fun y : Space m => h y.1 * (Y y).1) • radialField) +
      (fun y : Space m => (k y.1 - h y.1) * eta y (Y y)) • Xi := by
    funext y
    exact shapeField_apply h k Y y
  erw [hfun, (referenceConnection m).isCovariantDerivativeOnUniv.add
    (mdifferentiableAt_sub_section hT1 hT2) hT3,
    (referenceConnection m).isCovariantDerivativeOnUniv.sub hT1 hT2]
  simp only [add_apply, sub_apply]
  erw [(referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hy hhr u,
    (referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hr (hhr.mul hR) u,
    (referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hx ((hkr.sub hhr).mul hE) u,
    referenceConnection_radial, referenceConnection_Xi]
  erw [mvfderiv_fun_mul hhr hR, mvfderiv_fun_mul (hkr.sub hhr) hE,
    mvfderiv_fun_sub hkr hhr]
  simp only [add_apply, sub_apply, smul_apply]
  erw [radial_comp_mvfderiv h q u, radial_comp_mvfderiv k q u, radial_deriv hy u, eta_deriv hy u]
  simp only [BergerBaseCurvature.S, BergerBaseCurvature.Q, BergerBaseCurvature.dS,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, BergerBaseCurvature.pair_apply,
    ContinuousLinearMap.coe_coe, ← referenceForm_eq_inner, referenceForm_radial,
    referenceForm_Xi, smul_zero, zero_add, Pi.mul_apply, Pi.sub_apply]
  module

end
end RicciVerification.VariableBerger
