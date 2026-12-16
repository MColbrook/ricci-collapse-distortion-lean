module

public import RicciVerification.VariableBergerDifferenceCurvature
public import RicciVerification.BergerCurvature
public import RicciVerification.VariableBergerHessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Genuine curvature and Ricci tensor of the varying Berger metric
`dr²+A(r)gH+B(r)η²`. The connection is the actual Levi-Civita connection;
its covariant derivative and curvature are computed before taking the
finite-dimensional trace. No curvature expression is an assumption. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

local instance curvatureReferenceConnectionSmooth (m : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (referenceConnection m) ∞ := by
  unfold referenceConnection
  infer_instance

def coefficientH (A : ℝ → ℝ) (r : ℝ) : ℝ := deriv A r / (2 * A r)
def coefficientK (B : ℝ → ℝ) (r : ℝ) : ℝ := deriv B r / (2 * B r)
def coefficientL (A : ℝ → ℝ) (r : ℝ) : ℝ := deriv A r / 2
def coefficientM (B : ℝ → ℝ) (r : ℝ) : ℝ := deriv B r / 2
def coefficientC (A B : ℝ → ℝ) (r : ℝ) : ℝ := B r / A r - 1

theorem contDiff_coefficientH {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ r, 0 < A r) : ContDiff ℝ ∞ (coefficientH A) := by
  have hd : ContDiff ℝ ∞ (deriv A) := by simpa using hA.deriv'
  exact hd.div (contDiff_const.mul hA) (fun r => mul_ne_zero (by norm_num) (hAp r).ne')

theorem contDiff_coefficientK {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ r, 0 < B r) : ContDiff ℝ ∞ (coefficientK B) :=
  contDiff_coefficientH hB hBp

theorem contDiff_coefficientL {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (coefficientL A) := by
  have hd : ContDiff ℝ ∞ (deriv A) := by simpa using hA.deriv'
  exact hd.div_const 2

theorem contDiff_coefficientM {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (coefficientM B) := contDiff_coefficientL hB

theorem contDiff_coefficientC {A B : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hAp : ∀ r, 0 < A r) :
    ContDiff ℝ ∞ (coefficientC A B) :=
  (hB.div hA (fun r => (hAp r).ne')).sub contDiff_const

theorem connectionDifference_eq_D {m : ℕ} (A B : ℝ → ℝ) (q : Space m)
    (y u : TangentSpace (model m) q) :
    connectionDifference A B q y u =
      BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
        (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
        (coefficientM B q.1) (coefficientC A B q.1) u y := by
  rw [connectionDifference_apply]
  simp only [BergerBaseAlgebra.difference, BergerBaseAlgebra.shape,
    BergerBaseAlgebra.horizontalVector, BergerBaseAlgebra.shapeForm,
    BergerBaseAlgebra.horizontal, referenceBilinear_eval,
    BergerBaseCurvature.D_apply, BergerBaseCurvature.S, BergerBaseCurvature.Q,
    BergerBaseCurvature.K_apply, BergerBaseCurvature.H, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, BergerBaseCurvature.pair_apply,
    ContinuousLinearMap.coe_coe, ← referenceForm_eq_inner,
    referenceForm_radial, referenceForm_Xi, coefficientH, coefficientK,
    coefficientL, coefficientM, coefficientC]
  module

theorem connectionDifference_eq_differenceField {m : ℕ} (A B : ℝ → ℝ)
    (U Y : (q : Space m) → TangentSpace (model m) q) :
    (fun q => connectionDifference A B q (Y q) (U q)) =
      differenceField (coefficientH A) (coefficientK B) (coefficientL A)
        (coefficientM B) (coefficientC A B) U Y := by
  funext q
  rw [connectionDifference_eq_D, differenceField_eq_D]

theorem contMDiff_connectionDifference_fields {m : ℕ} {A B : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, connectionDifference A B q (Y q) (U q)⟩ :
        TangentBundle (model m) (Space m))) := by
  have h := contMDiff_differenceField (contDiff_coefficientH hA hAp)
    (contDiff_coefficientK hB hBp) (contDiff_coefficientL hA)
    (contDiff_coefficientM hB) (contDiff_coefficientC hA hB hAp) hU hY
  simpa only [← connectionDifference_eq_differenceField] using h

/-- Actual reference curvature of the line times the canonical unit sphere. -/
theorem referenceConnection_curvatureTensor {m : ℕ} (q : Space m)
    (u v w : TangentSpace (model m) q) :
    (referenceConnection m).curvatureTensor q u v w =
      (referenceForm q v w - v.1 * w.1) • (u - u.1 • radialField q) -
      (referenceForm q u w - u.1 * w.1) • (v - v.1 • radialField q) := by
  have h := tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod
    (I := 𝓘(ℝ, ℝ)) (J := Hopf.model m) q u v w
  simp only [tangentSpaceProdEquiv_apply, curvatureTensor_leviCivitaConnection_model_space,
    LinearMap.zero_apply] at h
  rw [TauCeti.curvatureTensor_sphere] at h
  change (referenceConnection m).curvatureTensor q u v w = _ at h
  rw [h]
  apply Prod.ext
  · change 0 = _ * (u.1 - u.1 * 1) - _ * (v.1 - v.1 * 1)
    ring
  · let U : TangentSpace (Hopf.model m) q.2 := u.2
    let V : TangentSpace (Hopf.model m) q.2 := v.2
    let W : TangentSpace (Hopf.model m) q.2 := w.2
    change inner ℝ V W • U - inner ℝ U W • V =
      (v.1 * w.1 + Hopf.roundForm q.2 V W - v.1 * w.1) •
        (U - u.1 • (0 : TangentSpace (Hopf.model m) q.2)) -
      (u.1 * w.1 + Hopf.roundForm q.2 U W - u.1 * w.1) •
        (V - v.1 • (0 : TangentSpace (Hopf.model m) q.2))
    simp only [add_sub_cancel_left, smul_zero, sub_zero, Hopf.roundForm_eq_inner]


variable {m : ℕ} (A B : ℝ → ℝ)
  (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
  (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)

include hA hB hAp hBp in
theorem referenceConnection_connectionDifference
    {U Y : (q : Space m) → TangentSpace (model m) q}
    (hU : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, U q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) (u : TangentSpace (model m) q) :
    referenceConnection m (fun y => connectionDifference A B y (Y y) (U y)) q u =
      connectionDifference A B q (Y q) (referenceConnection m U q u) +
      connectionDifference A B q (referenceConnection m Y q u) (U q) +
      BergerBaseCurvature.dD (radialField q) (Xi q) (Phi q).toLinearMap
        (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
        (coefficientM B q.1) (coefficientC A B q.1)
        (deriv (coefficientH A) q.1) (deriv (coefficientK B) q.1)
        (deriv (coefficientL A) q.1) (deriv (coefficientM B) q.1)
        (deriv (coefficientC A B) q.1) u (U q) (Y q) := by
  rw [connectionDifference_eq_differenceField,
    referenceConnection_differenceField (contDiff_coefficientH hA hAp)
      (contDiff_coefficientK hB hBp) (contDiff_coefficientL hA)
      (contDiff_coefficientM hB) (contDiff_coefficientC hA hB hAp) hU hY,
    connectionDifference_eq_D, connectionDifference_eq_D]

def curvatureEnd {m : ℕ} (A B : ℝ → ℝ) (q : Space m)
    (u v : TangentSpace (model m) q) :
    TangentSpace (model m) q →ₗ[ℝ] TangentSpace (model m) q :=
  BergerBaseCurvature.curvatureEnd (radialField q) (Xi q) (Phi q).toLinearMap
    (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
    (coefficientM B q.1) (coefficientC A B q.1)
    (deriv (coefficientH A) q.1) (deriv (coefficientK B) q.1)
    (deriv (coefficientL A) q.1) (deriv (coefficientM B) q.1)
    (deriv (coefficientC A B) q.1) u v

include hA hB hAp hBp in
theorem curvatureOperator_connection
    {X Y Z : (q : Space m) → TangentSpace (model m) q}
    (hX : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Z q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) :
    (connection m A B).curvatureOperator X Y Z q =
      curvatureEnd A B q (Y q) (Z q) (X q) := by
  have hX' := hX.mdifferentiableAt (x := q) (by simp)
  have hY' := hY.mdifferentiableAt (x := q) (by simp)
  have hXZ := ((referenceConnection m).contMDiff_apply hX hZ).mdifferentiableAt (x := q) (by simp)
  have hYZ := ((referenceConnection m).contMDiff_apply hY hZ).mdifferentiableAt (x := q) (by simp)
  have hAX := (contMDiff_connectionDifference_fields hA hB hAp hBp hX hZ).mdifferentiableAt (x := q) (by simp)
  have hAY := (contMDiff_connectionDifference_fields hA hB hAp hBp hY hZ).mdifferentiableAt (x := q) (by simp)
  change ((referenceConnection m).addOneForm (connectionDifference A B)).curvatureOperator X Y Z q = _
  rw [curvatureOperator_addOneForm_of_torsion_eq_zero (referenceConnection m)
    (referenceConnection_torsion m) _ hX' hY' hXZ hYZ hAX hAY,
    referenceConnection_connectionDifference A B hA hB hAp hBp hY hZ,
    referenceConnection_connectionDifference A B hA hB hAp hBp hX hZ]
  rw [← (referenceConnection m).curvatureTensor_apply q hX hY hZ,
    referenceConnection_curvatureTensor]
  have hSym (u v : TangentSpace (model m) q) :
      BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
        (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
        (coefficientM B q.1) (coefficientC A B q.1) u v =
      BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
        (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
        (coefficientM B q.1) (coefficientC A B q.1) v u := by
    rw [← connectionDifference_eq_D, ← connectionDifference_eq_D]
    exact connectionDifference_symm A B q v u
  simp only [connectionDifference_eq_D, curvatureEnd,
    BergerBaseCurvature.curvatureEnd, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, BergerBaseCurvature.derivativeFirst_apply,
    BergerBaseCurvature.derivativeSecond_apply, BergerBaseCurvature.referenceEnd_apply,
    ← referenceForm_eq_inner, referenceForm_radial]
  rw [hSym (BergerBaseCurvature.D (radialField q) (Xi q) (Phi q).toLinearMap
      (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
      (coefficientM B q.1) (coefficientC A B q.1) (Y q) (Z q)) (X q),
    hSym (Z q) (X q)]
  abel

theorem curvatureOperator_leviCivitaConnection
    {X Y Z : (q : Space m) → TangentSpace (model m) q}
    (hX : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, X q⟩ : TangentBundle (model m) (Space m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Y q⟩ : TangentBundle (model m) (Space m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun q => (⟨q, Z q⟩ : TangentBundle (model m) (Space m))))
    (q : Space m) :
    (leviCivitaConnection m A B hA hB hAp hBp).curvatureOperator X Y Z q =
      curvatureEnd A B q (Y q) (Z q) (X q) := by
  have hEq : ∀ ⦃W : (q : Space m) → TangentSpace (model m) q⦄ ⦃y : Space m⦄,
      MDifferentiableAt (model m) (model m).tangent
        (fun q => (⟨q, W q⟩ : TangentBundle (model m) (Space m))) y →
      leviCivitaConnection m A B hA hB hAp hBp W y = connection m A B W y := by
    intro W y hW
    ext u
    exact leviCivitaConnection_apply A B hA hB hAp hBp hW u
  have hXZ := (((referenceConnection m).contMDiff_apply hX hZ).add_section
    (contMDiff_connectionDifference_fields hA hB hAp hBp hX hZ)).mdifferentiableAt (x := q) (by simp)
  have hYZ := (((referenceConnection m).contMDiff_apply hY hZ).add_section
    (contMDiff_connectionDifference_fields hA hB hAp hBp hY hZ)).mdifferentiableAt (x := q) (by simp)
  rw [curvatureOperator_congr_covariantDerivative
    (leviCivitaConnection m A B hA hB hAp hBp) hEq (hZ.mdifferentiable (by simp)) hXZ hYZ]
  exact curvatureOperator_connection A B hA hB hAp hBp hX hY hZ q


local instance variableLeviCivitaSmooth :
    CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection m A B hA hB hAp hBp) ∞ :=
  Berger.metricLeviCivitaConnection_contMDiff (riemannianMetric m A B hA hB hAp hBp)

/-- The full actual curvature tensor, before any trace or inequality. -/
theorem curvatureTensor_leviCivitaConnection (q : Space m)
    (w u v : TangentSpace (model m) q) :
    (leviCivitaConnection m A B hA hB hAp hBp).curvatureTensor q w u v =
      curvatureEnd A B q u v w := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    (model m) (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ w
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    (model m) (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ u
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    (model m) (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ v
  rw [(leviCivitaConnection m A B hA hB hAp hBp).curvatureTensor_apply q hX hY hZ]
  exact curvatureOperator_leviCivitaConnection A B hA hB hAp hBp hX hY hZ q

theorem Phi_sq_product (q : Space m) (u : TangentSpace (model m) q) :
    Phi q (Phi q u) = -u + u.1 • radialField q + eta q u • Xi q := by
  let U : TangentSpace (Hopf.model m) q.2 := u.2
  rw [Phi_apply, Phi_apply]
  apply Prod.ext
  · change 0 = -u.1 + u.1 * 1 + eta q u * 0
    ring
  · change Hopf.Phi q.2 (Hopf.Phi q.2 U) =
      -U + u.1 • (0 : TangentSpace (Hopf.model m) q.2) + Hopf.eta q.2 U • Hopf.Xi q.2
    rw [Hopf.Phi_sq]
    simp

def ricciForm (q : Space m) (u v : TangentSpace (model m) q) : ℝ :=
  (-2 * (m : ℝ) * (deriv (coefficientH A) q.1 + coefficientH A q.1 ^ 2) -
      deriv (coefficientK B) q.1 - coefficientK B q.1 ^ 2) * u.1 * v.1 +
  (2 * (m : ℝ) - 2 * coefficientC A B q.1 - deriv (coefficientL A) q.1 -
      ((2 * (m : ℝ) - 2) * coefficientH A q.1 + coefficientK B q.1) * coefficientL A q.1) *
    (referenceForm q u v - u.1 * v.1 - eta q u * eta q v) +
  (2 * (m : ℝ) * (1 + coefficientC A B q.1) ^ 2 - deriv (coefficientM B) q.1 -
      (2 * (m : ℝ) * coefficientH A q.1 - coefficientK B q.1) * coefficientM B q.1) *
    eta q u * eta q v

/-- Actual Ricci trace on every native tangent pair, including mixed terms. -/
theorem ricciTensor_leviCivitaConnection (q : Space m)
    (u v : TangentSpace (model m) q) :
    (leviCivitaConnection m A B hA hB hAp hBp).ricciTensor q u v = ricciForm A B q u v := by
  rw [CovariantDerivative.ricciTensor_apply]
  have hEnd : (((leviCivitaConnection m A B hA hB hAp hBp).curvatureTensor q).flip u).flip v =
      curvatureEnd A B q u v := by
    ext w
    exact curvatureTensor_leviCivitaConnection A B hA hB hAp hBp q w u v
  rw [hEnd]
  have ht := BergerBaseCurvature.trace_curvatureEnd (radialField q) (Xi q) (Phi q).toLinearMap
    (by rw [← referenceForm_eq_inner, radial_unit])
    (by rw [← referenceForm_eq_inner, Xi_unit])
    (by rw [← referenceForm_eq_inner, radial_Xi_orthogonal])
    (by simpa only [ContinuousLinearMap.coe_coe] using Phi_radial q)
    (by simpa only [ContinuousLinearMap.coe_coe] using Phi_Xi q)
    (fun x y => by simpa only [ContinuousLinearMap.coe_coe, ← referenceForm_eq_inner] using Phi_skew q x y)
    (fun x => by simpa only [ContinuousLinearMap.coe_coe, ← referenceForm_eq_inner,
      referenceForm_radial, referenceForm_Xi] using Phi_sq_product q x)
    (coefficientH A q.1) (coefficientK B q.1) (coefficientL A q.1)
    (coefficientM B q.1) (coefficientC A B q.1)
    (deriv (coefficientH A) q.1) (deriv (coefficientK B) q.1)
    (deriv (coefficientL A) q.1) (deriv (coefficientM B) q.1)
    (deriv (coefficientC A B) q.1) u v
  have hdim : Module.finrank ℝ (TangentSpace (model m) q) = 2 * m + 2 := by
    simp [TangentSpace, model, Hopf.model]
    omega
  dsimp only [curvatureEnd]
  rw [ht, hdim]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, BergerBaseCurvature.H,
    ← referenceForm_eq_inner, referenceForm_radial, referenceForm_Xi, ricciForm]
  ring

/-- Exact Ricci tensor of the supplied genuine smooth metric object. -/
theorem riemannianMetric_ricciTensor (q : Space m)
    (u v : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).ricciTensor q u v = ricciForm A B q u v := by
  rw [Berger.metric_ricciTensor_eq_metricConnection]
  change (leviCivitaConnection m A B hA hB hAp hBp).ricciTensor q u v = _
  exact ricciTensor_leviCivitaConnection A B hA hB hAp hBp q u v

end
end RicciVerification.VariableBerger
