module

public import RicciVerification.BergerConnection
public import RicciVerification.BergerTrace
public import RicciVerification.HopfPhiConnection
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Actual curvature of the constant Berger metric

The computation uses Tau Ceti's checked curvature transformation for a
connection plus an endomorphism-valued one-form, and the actual round Hopf
derivative identities. Its sign convention is `R(X,Y)Z = ∇X ∇Y Z - ∇Y ∇X Z - ∇[X,Y] Z`.
No curvature or Ricci expression is assumed.
-/

@[expose] public section

open Bundle CovariantDerivative TauCeti.Manifold VectorField
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 200000

namespace RicciVerification.Berger

noncomputable section

open Hopf
attribute [local instance] Compact.hopfDimension

local instance roundConnectionSmooth (m : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (roundConnection m) ∞ := by
  unfold roundConnection
  infer_instance

theorem contMDiff_correction_fields {m : ℕ} (c : ℝ)
    {Y Z : (z : Sphere m) → TangentSpace (model m) z}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m)))) :
    ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, correction c (eta z) (Phi z) (Y z) (Z z)⟩ :
        TangentBundle (model m) (Sphere m))) := by
  have h := ((contMDiff_eta_field hY).smul_section (contMDiff_Phi_field hZ)).add_section
    ((contMDiff_eta_field hZ).smul_section (contMDiff_Phi_field hY))
  convert! h.const_smul_section (a := c) using 1

/-- Covariant derivative of the actual connection perturbation. -/
theorem roundConnection_correction {m : ℕ} (c : ℝ)
    {Y Z : (z : Sphere m) → TangentSpace (model m) z}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m))))
    (z : Sphere m) (u : TangentSpace (model m) z) :
    roundConnection m (fun y => correction c (eta y) (Phi y) (Y y) (Z y)) z u =
      correction c (eta z) (Phi z) (roundConnection m Y z u) (Z z) +
        correction c (eta z) (Phi z) (Y z) (roundConnection m Z z u) +
        correctionDerivative c (roundForm z) (eta z) (Phi z) (Xi z) u (Y z) (Z z) := by
  have hηY := (contMDiff_eta_field hY).mdifferentiableAt (x := z) (by simp)
  have hηZ := (contMDiff_eta_field hZ).mdifferentiableAt (x := z) (by simp)
  have hΦY := (contMDiff_Phi_field hY).mdifferentiableAt (x := z) (by simp)
  have hΦZ := (contMDiff_Phi_field hZ).mdifferentiableAt (x := z) (by simp)
  have hfun : (fun y => correction c (eta y) (Phi y) (Y y) (Z y)) =
      c • ((fun y => eta y (Y y)) • (fun y => Phi y (Z y)) +
        (fun y => eta y (Z y)) • (fun y => Phi y (Y y))) := by
    funext y
    rfl
  rw [hfun, (roundConnection m).isCovariantDerivativeOnUniv.smul_const c
    (mdifferentiableAt_add_section (hηY.smul_section hΦZ) (hηZ.smul_section hΦY)),
    (roundConnection m).isCovariantDerivativeOnUniv.add
      (hηY.smul_section hΦZ) (hηZ.smul_section hΦY)]
  simp only [smul_apply, add_apply]
  rw [(roundConnection m).isCovariantDerivativeOnUniv.leibniz_apply hΦZ hηY u,
    (roundConnection m).isCovariantDerivativeOnUniv.leibniz_apply hΦY hηZ u,
    roundConnection_Phi hY z u, roundConnection_Phi hZ z u,
    roundConnection_eta_deriv (hY.mdifferentiableAt (x := z) (by simp)) u,
    roundConnection_eta_deriv (hZ.mdifferentiableAt (x := z) (by simp)) u]
  simp only [correction_apply, correctionDerivative, map_add, map_smul,
    add_apply, smul_apply]
  module

def curvatureCorrection {m : ℕ} (c : ℝ) (z : Sphere m)
    (u v w : TangentSpace (model m) z) : TangentSpace (model m) z :=
  c • (roundForm z (Phi z u) w • Phi z v - roundForm z (Phi z v) w • Phi z u +
    (2 * roundForm z (Phi z u) v) • Phi z w +
    ((2 + c) * eta z w) • (eta z v • u - eta z u • v) +
    (-(eta z v) * roundForm z u w + eta z u * roundForm z v w) • Xi z)

theorem curvatureOperator_connection {m : ℕ} (A B : ℝ)
    {X Y Z : (z : Sphere m) → TangentSpace (model m) z}
    (hX : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, X z⟩ : TangentBundle (model m) (Sphere m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m))))
    (z : Sphere m) :
    (connection m A B).curvatureOperator X Y Z z =
      (roundConnection m).curvatureOperator X Y Z z +
        curvatureCorrection (B / A - 1) z (X z) (Y z) (Z z) := by
  let c := B / A - 1
  have hX' := hX.mdifferentiableAt (x := z) (by simp)
  have hY' := hY.mdifferentiableAt (x := z) (by simp)
  have hXZ := ((roundConnection m).contMDiff_apply hX hZ).mdifferentiableAt (x := z) (by simp)
  have hYZ := ((roundConnection m).contMDiff_apply hY hZ).mdifferentiableAt (x := z) (by simp)
  have hAX := (contMDiff_correction_fields c hZ hX).mdifferentiableAt (x := z) (by simp)
  have hAY := (contMDiff_correction_fields c hZ hY).mdifferentiableAt (x := z) (by simp)
  change ((roundConnection m).addOneForm (fun y => correction c (eta y) (Phi y))).curvatureOperator
    X Y Z z = _
  rw [curvatureOperator_addOneForm_of_torsion_eq_zero (roundConnection m)
    (roundConnection_torsion m) _ hX' hY' hXZ hYZ hAX hAY,
    roundConnection_correction c hZ hY z (X z),
    roundConnection_correction c hZ hX z (Y z)]
  have h := correction_curvature c (roundForm z) (eta z) (Phi z) (Xi z)
    (fun u v => by rw [roundForm_apply, roundForm_apply, real_inner_comm])
    (Phi_skew z) (eta_Phi z) (Phi_sq z) (X z) (Y z) (Z z)
  change _ = _ + curvatureCorrection c z (X z) (Y z) (Z z)
  unfold curvatureCorrection
  rw [← h]
  abel

theorem metricLeviCivitaConnection_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) :
    CovariantDerivative.ContMDiffCovariantDerivative (metricLeviCivitaConnection g) ∞ := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  simpa only [metricLeviCivitaConnection] using
    (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.leviCivitaConnection I M) ∞)

attribute [local instance] metricLeviCivitaConnection_contMDiff

local instance bergerLeviCivitaSmooth (m : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection m A B hA hB) ∞ :=
  metricLeviCivitaConnection_contMDiff (riemannianMetric m A B hA hB)

theorem metric_ricciTensor_eq_metricConnection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) (x : M) :
    g.ricciTensor x = (metricLeviCivitaConnection g).ricciTensor x := by
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.of_le (by simp), fun _ _ _ => rfl⟩
  rw [g.ricciTensor_eq_ricciTensor_leviCivitaConnection (by rfl)]
  congr 1

theorem curvatureOperator_leviCivitaConnection {m : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    {X Y Z : (z : Sphere m) → TangentSpace (model m) z}
    (hX : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, X z⟩ : TangentBundle (model m) (Sphere m))))
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))))
    (hZ : ContMDiff (model m) (model m).tangent ∞
      (fun z => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m))))
    (z : Sphere m) :
    (leviCivitaConnection m A B hA hB).curvatureOperator X Y Z z =
      (connection m A B).curvatureOperator X Y Z z := by
  have hEq : ∀ ⦃W : (z : Sphere m) → TangentSpace (model m) z⦄ ⦃y : Sphere m⦄,
      MDifferentiableAt (model m) (model m).tangent
        (fun z => (⟨z, W z⟩ : TangentBundle (model m) (Sphere m))) y →
      leviCivitaConnection m A B hA hB W y = connection m A B W y := by
    intro W y hW
    ext u
    exact leviCivitaConnection_apply hA hB hW u
  have hXZ : MDifferentiableAt (model m) (model m).tangent
      (fun y => (⟨y, connection m A B Z y (X y)⟩ : TangentBundle (model m) (Sphere m))) z := by
    change MDifferentiableAt (model m) (model m).tangent
      (fun y => (⟨y, roundConnection m Z y (X y) +
        correction (B / A - 1) (eta y) (Phi y) (Z y) (X y)⟩ :
          TangentBundle (model m) (Sphere m))) z
    exact (((roundConnection m).contMDiff_apply hX hZ).add_section
      (contMDiff_correction_fields (B / A - 1) hZ hX)).mdifferentiableAt (by simp)
  have hYZ : MDifferentiableAt (model m) (model m).tangent
      (fun y => (⟨y, connection m A B Z y (Y y)⟩ : TangentBundle (model m) (Sphere m))) z := by
    change MDifferentiableAt (model m) (model m).tangent
      (fun y => (⟨y, roundConnection m Z y (Y y) +
        correction (B / A - 1) (eta y) (Phi y) (Z y) (Y y)⟩ :
          TangentBundle (model m) (Sphere m))) z
    exact (((roundConnection m).contMDiff_apply hY hZ).add_section
      (contMDiff_correction_fields (B / A - 1) hZ hY)).mdifferentiableAt (by simp)
  exact curvatureOperator_congr_covariantDerivative (leviCivitaConnection m A B hA hB) hEq
    (hZ.mdifferentiable (by simp)) hXZ hYZ

/-- Full actual curvature tensor of the constructed constant Berger metric. -/
theorem curvatureTensor_leviCivitaConnection {m : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (z : Sphere m)
    (u v w : TangentSpace (model m) z) :
    (leviCivitaConnection m A B hA hB).curvatureTensor z u v w =
      roundForm z v w • u - roundForm z u w • v +
        curvatureCorrection (B / A - 1) z u v w := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    (model m) (EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    (model m) (EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq
    (model m) (EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ w
  rw [(leviCivitaConnection m A B hA hB).curvatureTensor_apply z hX hY hZ,
    curvatureOperator_leviCivitaConnection hA hB hX hY hZ z,
    curvatureOperator_connection A B hX hY hZ z,
    ← (roundConnection m).curvatureTensor_apply z hX hY hZ]
  change (CovariantDerivative.leviCivitaConnection (model m) (Sphere m)).curvatureTensor
    z (X z) (Y z) (Z z) + _ = _
  rw [TauCeti.curvatureTensor_sphere, ← roundForm_eq_inner, ← roundForm_eq_inner]

theorem ricciTensor_leviCivitaConnection {m : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (z : Sphere m)
    (u v : TangentSpace (model m) z) :
    (leviCivitaConnection m A B hA hB).ricciTensor z u v =
      (2 * (m : ℝ) + 1 - 1 - 2 * (B / A - 1)) * roundForm z u v +
        (B / A - 1) * (2 + (2 + (B / A - 1)) * (2 * (m : ℝ) + 1 - 1)) *
          eta z u * eta z v := by
  rw [CovariantDerivative.ricciTensor_apply]
  have hEnd : (((leviCivitaConnection m A B hA hB).curvatureTensor z).flip u).flip v =
      BergerTrace.curvatureEnd (Xi z) (Phi z).toLinearMap (B / A - 1) u v := by
    ext w
    change (leviCivitaConnection m A B hA hB).curvatureTensor z w u v = _
    rw [curvatureTensor_leviCivitaConnection hA hB, BergerTrace.curvatureEnd_apply]
    simp only [curvatureCorrection, ContinuousLinearMap.coe_coe, ← roundForm_eq_inner, roundForm_Xi]
    module
  rw [hEnd]
  have h := BergerTrace.trace_curvatureEnd (Xi z) (Phi z).toLinearMap (B / A - 1)
    (by rw [← roundForm_eq_inner, roundForm_Xi_Xi])
    (fun x y => by simpa only [ContinuousLinearMap.coe_coe, ← roundForm_eq_inner] using Phi_skew z x y)
    (fun x => by simpa only [ContinuousLinearMap.coe_coe, ← roundForm_eq_inner, roundForm_Xi] using Phi_sq z x) u v
  have hdim : Module.finrank ℝ (TangentSpace (model m) z) = 2 * m + 1 := by
    simp [TangentSpace, model]
  simpa only [hdim, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    ← roundForm_eq_inner, roundForm_Xi] using h

/-- Exact Ricci tensor of the actual metric, decomposed into its genuine
round-horizontal and Hopf-circle components. -/
theorem riemannianMetric_ricciTensor {m : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (z : Sphere m)
    (u v : TangentSpace (model m) z) :
    (riemannianMetric m A B hA hB).ricciTensor z u v =
      (2 * ((m : ℝ) + 1) - 2 * (B / A)) * Compact.hopfHorizontalForm z u v +
        (2 * (m : ℝ) * (B / A) ^ 2) * (eta z u * eta z v) := by
  rw [metric_ricciTensor_eq_metricConnection]
  change (leviCivitaConnection m A B hA hB).ricciTensor z u v = _
  rw [ricciTensor_leviCivitaConnection hA hB]
  change _ = _ * (roundForm z u v - eta z u * eta z v) + _
  ring

end
end RicciVerification.Berger
