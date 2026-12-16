module

public import RicciVerification.VariableBergerSecondFormDerivative
public import RicciVerification.VariableBergerPhiDerivative
public import RicciVerification.VariableBergerConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Actual derivative of the contact correction and the complete varying
Berger connection difference. The actual curvature transformation is supplied
by Tau Ceti, with explicit differentiation of each coefficient and native
round Hopf field. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

def contactField {m : ℕ} (c : ℝ → ℝ)
    (U Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) :
    TangentSpace (model m) q :=
  c q.1 • (eta q (Y q) • Phi q (U q) + eta q (U q) • Phi q (Y q))

def contactDerivative {m : ℕ} (c cp : ℝ) (q : Space m)
    (u y z : TangentSpace (model m) q) : TangentSpace (model m) q :=
  (cp * u.1) • (eta q z • Phi q y + eta q y • Phi q z) +
  c • (referenceForm q (Phi q u) z • Phi q y +
    eta q z • (eta q y • (u - u.1 • radialField q) -
      (referenceForm q u y - u.1 * y.1) • Xi q) +
    referenceForm q (Phi q u) y • Phi q z +
    eta q y • (eta q z • (u - u.1 • radialField q) -
      (referenceForm q u z - u.1 * z.1) • Xi q))

theorem contMDiff_contactField {m : ℕ} {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, contactField c U Y q⟩ : TangentBundle (model m) (Space m))) := by
  have ht := ((contMDiff_eta_product_field hY).smul_section (contMDiff_Phi_field hU)).add_section
    ((contMDiff_eta_product_field hU).smul_section (contMDiff_Phi_field hY))
  convert! (contMDiff_radial_composition hc).smul_section ht using 1

/-- Actual contact correction derivative, including the radial change of c. -/
theorem referenceConnection_contactField {m : ℕ} {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (contactField c U Y) q u =
      c q.1 • (eta q (Y q) • Phi q (referenceConnection m U q u) +
        eta q (referenceConnection m U q u) • Phi q (Y q)) +
      c q.1 • (eta q (referenceConnection m Y q u) • Phi q (U q) +
        eta q (U q) • Phi q (referenceConnection m Y q u)) +
      contactDerivative (c q.1) (deriv c q.1) q u (U q) (Y q) := by
  have hy := hY.mdifferentiableAt (x := q) (by simp)
  have hu := hU.mdifferentiableAt (x := q) (by simp)
  have hηY := eta_mdifferentiableAt hy
  have hηU := eta_mdifferentiableAt hu
  have hΦY := (contMDiff_Phi_field hY).mdifferentiableAt (x := q) (by simp)
  have hΦU := (contMDiff_Phi_field hU).mdifferentiableAt (x := q) (by simp)
  have hcr := (contMDiff_radial_composition (m := m) hc).mdifferentiableAt (x := q) (by simp)
  have hsum := mdifferentiableAt_add_section (hηY.smul_section hΦU) (hηU.smul_section hΦY)
  have hfun : contactField c U Y =
      (fun y : Space m => c y.1) •
        ((fun y : Space m => eta y (Y y)) • (fun y => Phi y (U y)) +
          (fun y : Space m => eta y (U y)) • (fun y => Phi y (Y y))) := rfl
  erw [hfun, (referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hsum hcr u,
    (referenceConnection m).isCovariantDerivativeOnUniv.add
      (hηY.smul_section hΦU) (hηU.smul_section hΦY)]
  simp only [add_apply]
  erw [(referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hΦU hηY u,
    (referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hΦY hηU u,
    referenceConnection_Phi hU q u, referenceConnection_Phi hY q u,
    eta_deriv hu u, eta_deriv hy u, radial_comp_mvfderiv c q u]
  simp only [contactDerivative, Pi.smul_apply', Pi.smul_apply, Pi.add_apply]
  module

def differenceField {m : ℕ} (h k L M c : ℝ → ℝ)
    (U Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) :
    TangentSpace (model m) q :=
  (U q).1 • shapeField h k Y q + (Y q).1 • shapeField h k U q -
    secondFormField L M U Y q • radialField q + contactField c U Y q

theorem differenceField_eq_D {m : ℕ} (h k L M c : ℝ → ℝ)
    (U Y : (q : Space m) → TangentSpace (model m) q) (q : Space m) :
    differenceField h k L M c U Y q =
      BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
        (h q.1) (k q.1) (L q.1) (M q.1) (c q.1) (U q) (Y q) := by
  simp only [differenceField, BergerBaseCurvature.D_apply,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi,
    ← secondFormField_eq_K, shapeField, contactField, ContinuousLinearMap.coe_coe]


theorem contMDiff_differenceField {m : ℕ} {h k L M c : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M) (hc : ContDiff ℝ ∞ c)
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, differenceField h k L M c U Y q⟩ : TangentBundle (model m) (Space m))) := by
  have ht := (((contMDiff_radial_field_coefficient hU).smul_section
    (contMDiff_shapeField hh hk hY)).add_section
      ((contMDiff_radial_field_coefficient hY).smul_section
        (contMDiff_shapeField hh hk hU))).sub_section
      ((contMDiff_secondFormField hL hM hU hY).smul_section (contMDiff_radial m))
  convert! ht.add_section (contMDiff_contactField hc hU hY) using 1

/-- Actual full covariant derivative of the complete connection difference. -/
theorem referenceConnection_differenceField {m : ℕ} {h k L M c : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M) (hc : ContDiff ℝ ∞ c)
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (differenceField h k L M c U Y) q u =
      BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
        (h q.1) (k q.1) (L q.1) (M q.1) (c q.1)
        (referenceConnection m U q u) (Y q) +
      BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
        (h q.1) (k q.1) (L q.1) (M q.1) (c q.1)
        (U q) (referenceConnection m Y q u) +
      BergerBaseCurvature.dD (radialField q) (Xi q) (Phi q).toLinearMap
        (h q.1) (k q.1) (L q.1) (M q.1) (c q.1)
        (deriv h q.1) (deriv k q.1) (deriv L q.1) (deriv M q.1) (deriv c q.1)
        u (U q) (Y q) := by
  have hu := hU.mdifferentiableAt (x := q) (by simp)
  have hy := hY.mdifferentiableAt (x := q) (by simp)
  have hRU := radial_mdifferentiableAt hu
  have hRY := radial_mdifferentiableAt hy
  have hSY := (contMDiff_shapeField hh hk hY).mdifferentiableAt (x := q) (by simp)
  have hSU := (contMDiff_shapeField hh hk hU).mdifferentiableAt (x := q) (by simp)
  have hK := secondFormField_mdifferentiableAt hL hM hu hy
  have hR := (contMDiff_radial m).mdifferentiableAt (x := q) (by simp)
  have hC := (contMDiff_contactField hc hU hY).mdifferentiableAt (x := q) (by simp)
  have hT1 := hRU.smul_section hSY
  have hT2 := hRY.smul_section hSU
  have hT3 := hK.smul_section hR
  have hfun : differenceField h k L M c U Y =
      ((fun y : Space m => (U y).1) • shapeField h k Y +
        (fun y : Space m => (Y y).1) • shapeField h k U -
        secondFormField L M U Y • radialField) + contactField c U Y := rfl
  erw [hfun, (referenceConnection m).isCovariantDerivativeOnUniv.add
    (mdifferentiableAt_sub_section (mdifferentiableAt_add_section hT1 hT2) hT3) hC,
    (referenceConnection m).isCovariantDerivativeOnUniv.sub
      (mdifferentiableAt_add_section hT1 hT2) hT3,
    (referenceConnection m).isCovariantDerivativeOnUniv.add hT1 hT2]
  simp only [add_apply, sub_apply]
  erw [(referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hSY hRU u,
    (referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hSU hRY u,
    (referenceConnection m).isCovariantDerivativeOnUniv.leibniz_apply hR hK u,
    referenceConnection_shapeField hh hk hY q u,
    referenceConnection_shapeField hh hk hU q u,
    radial_deriv hu u, radial_deriv hy u, referenceConnection_radial,
    secondFormField_deriv hL hM hu hy u,
    referenceConnection_contactField hc hU hY q u]
  simp only [BergerBaseCurvature.D_apply, BergerBaseCurvature.dD,
    BergerBaseCurvature.phiLast, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    BergerBaseCurvature.pair_apply, ContinuousLinearMap.coe_coe,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi,
    shapeField, contactDerivative, secondFormField_eq_K, smul_zero, zero_add,
    Pi.smul_apply', Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  module

end
end RicciVerification.VariableBerger
